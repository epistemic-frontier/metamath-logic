"""Enforce canonical authoring tokens at formula call sites, independently of parsing."""

from __future__ import annotations

import argparse
import ast
import io
import re
import tokenize
from collections.abc import Iterator
from pathlib import Path

SPELLING = {
    **dict(zip("ph ps ch th ta et ze si rh mu la ka".split(), "φψχθτηζσρμλκ", strict=True)),
    "->": "→",
    "-.": "¬",
    "/\\": "∧",
    "\\/": "∨",
    "<->": "↔",
    "T.": "⊤",
    "F.": "⊥",
    "A.": "∀",
    "E.": "∃",
    "E!": "∃!",
    "E*": "∃*",
    "F/": "Ⅎ",
    "e.": "∈",
    "-/\\": "⊼",
    "-\\/": "⊽",
    "\\/_": "⊻",
    "⇒": "→",
    "~": "¬",
    "&": "∧",
    "|": "∨",
}
# Like the wff tokenizer, split at parentheses and whitespace only.
TOKEN = re.compile(r"[^()\s]+")
ALLOW = "# notation: allow-ascii"
ROOT = Path(__file__).resolve().parents[1]


def formulas(tree: ast.Module) -> Iterator[ast.expr]:
    parsers = {"wff"}
    for node in ast.walk(tree):
        if isinstance(node, ast.ImportFrom):
            parsers.update(a.asname for a in node.names if a.name == "wff" and a.asname)
    for call in ast.walk(tree):
        if not isinstance(call, ast.Call):
            continue
        func = call.func
        if isinstance(func, ast.Attribute) and func.attr in {"hyp", "ref", "raw", "_compile_str"}:
            index, keyword = 1, "expr_str"
            if isinstance(func.value, ast.Name) and func.value.id == "ProofBuilder":
                index += 1  # Unbound method with an explicit self.
        elif (isinstance(func, ast.Name) and func.id in parsers) or (
            isinstance(func, ast.Attribute) and func.attr == "wff"
        ):
            index, keyword = 0, "text"
        else:
            continue
        if len(call.args) > index:
            yield call.args[index]
        else:
            for arg in call.keywords:
                if arg.arg == keyword:
                    yield arg.value


def literal_text(expr: ast.expr) -> str:
    if isinstance(expr, ast.Constant) and isinstance(expr.value, str):
        return expr.value  # Includes adjacent string literals.
    if isinstance(expr, ast.JoinedStr):
        return "".join(literal_text(part) for part in expr.values)
    if isinstance(expr, ast.BinOp) and isinstance(expr.op, ast.Add):
        return literal_text(expr.left) + literal_text(expr.right)
    # Do not guess the value or token boundaries of a runtime substitution.
    return "\x00"


def check(path: Path, *, fix: bool = False) -> list[str]:
    source = path.read_text(encoding="utf-8")
    tree = ast.parse(source, filename=str(path))
    allowed: set[int] = set()
    if path.parent.name == "tests" and path.name.startswith("test_") and ALLOW in source:
        allowed = {
            token.start[0]
            for token in tokenize.generate_tokens(io.StringIO(source).readline)
            if token.type == tokenize.COMMENT and token.string == ALLOW
        }
    errors = []
    lines = source.encode().splitlines(keepends=True)
    for expr in sorted(formulas(tree), key=lambda e: (e.lineno, e.col_offset), reverse=True):
        if expr.end_lineno in allowed:
            continue
        text = literal_text(expr)
        bad = [t for t in dict.fromkeys(TOKEN.findall(text)) if t in SPELLING]
        if not bad:
            continue
        if (
            fix
            and isinstance(expr, ast.Constant)
            and expr.end_lineno == expr.lineno
            and expr.end_col_offset is not None
        ):
            # AST offsets are UTF-8 bytes. Only rewrite a single quoted token.
            line = lines[expr.lineno - 1]
            start, end = expr.col_offset, expr.end_col_offset
            raw = line[start:end].decode()
            tokens = list(tokenize.generate_tokens(io.StringIO(raw).readline))
            if sum(t.type == tokenize.STRING for t in tokens) == 1:
                new = TOKEN.sub(lambda m: SPELLING.get(m[0], m[0]), text)
                lines[expr.lineno - 1] = line[:start] + repr(new).encode() + line[end:]
                continue
        for token in bad:
            errors.append(f"{path}:{expr.lineno}: replace {token!r} with {SPELLING[token]!r}")
    if fix and b"".join(lines) != source.encode():
        updated = b"".join(lines)
        ast.parse(updated, filename=str(path))
        path.write_bytes(updated)
        return check(path)
    return errors[::-1]


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fix", action="store_true", help="rewrite simple single-line literals")
    args = parser.parse_args()
    errors = []
    for top in ("src/logic", "tests"):
        for path in sorted((ROOT / top).rglob("*.py")):
            if path.name in {"build.py", "_builtins.py", "_syntactic.py", "dv_contracts.py"}:
                continue
            errors.extend(check(path, fix=args.fix))
    for message in errors:
        print(message)
    print(f"{len(errors)} noncanonical formula spellings")
    return int(bool(errors))


if __name__ == "__main__":
    raise SystemExit(main())

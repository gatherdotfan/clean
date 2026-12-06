"""Prepare an isolated native test tree that checks both transaction parsers."""

import shutil
import sys
from pathlib import Path


def replace_once(text, original, replacement):
    if text.count(original) != 1:
        raise ValueError(f"expected exactly one {original.strip()!r} in Transaction.lean")
    return text.replace(original, replacement)


def prepare(work):
    root = Path(__file__).resolve().parents[2]
    for name in ("lib", "tests"):
        shutil.copytree(root / name, work / name)
    for name in ("client", "rt", "programs"):
        (work / name).symlink_to(root / name, target_is_directory=True)
    (work / "build").mkdir()
    (work / "build/leanc").symlink_to(root / "build/leanc")

    # Keep the new implementation under a private test name. Its normal callers
    # then resolve to wrappers that compare every field and the ending offset.
    path = work / "lib/Solana/Transaction.lean"
    source = path.read_text()
    for name, test_name in (("parseAt", "parseAtCurrent"), ("sign", "signOriginal"),
                            ("Transaction.serialize", "Transaction.serializeOriginal")):
        source = replace_once(source, f"\ndef {name} (", f"\ndef {test_name} (")
    fixtures = root / "tests/tx_reference"
    shutil.copyfile(fixtures / "allocs.lean", work / "tests/tx_parse_allocs.lean")
    shutil.copyfile(fixtures / "allocs.txt", work / "tests/expected/tx_parse_allocs.txt")
    checks = (fixtures / "parser.lean.inc").read_text() + "\n" + (fixtures / "generated.lean.inc").read_text()
    path.write_text(replace_once(source, "\ndef parse (", "\n" + checks + "\ndef parse ("))


if __name__ == "__main__":
    prepare(Path(sys.argv[1]))

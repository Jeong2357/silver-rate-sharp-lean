"""Collect labeled statements, displays and proof-body references in the pinned TeX file."""
import hashlib
import json
from pathlib import Path
import re
import sys


DIGEST = "99411c7f19e903803371bb8ffbdf55f98846367d2d41fee232783dd3eb8006f6"


def extract(path):
    raw = Path(path).read_bytes()
    body, marker, _ = raw.partition(br"\section*{Statements and Declarations}")
    if not marker:
        raise ValueError("Missing Statements and Declarations section")
    if hashlib.sha256(body).hexdigest() != DIGEST:
        raise ValueError("Manuscript digest does not match this revision")
    labels, proofs = {}, {}
    section = 0
    proof = None
    for i, line in enumerate(body.decode("utf8").splitlines(), 1):
        line = re.split(r"(?<!\\)%", line)[0]
        if line.startswith(r"\section*"):
            break
        if line.startswith(r"\section{"):
            section += 1
            prefix = "01234567ABC"[section]
            statement = display = 0
        match = re.match(r"\\begin\{(theorem|lemma|corollary|proposition)\}\\label\{(.*?)\}", line)
        if match:
            statement += 1
            result = match[2]
            labels[result] = dict(number=f"{prefix}.{statement}", kind=match[1], line=i)
        for label in re.findall(r"\\label\{((?:sc:)?eq:.*?)\}", line):
            display += 1
            labels[label] = dict(number=f"({prefix}.{display})", kind="equation", line=i)
        if line.startswith(r"\begin{proof}"):
            # A deferred proof names its own result in the heading.
            title = re.search(r"\\cref\{(.*?)\}", line)
            proof = title[1] if title else result
            assert proof not in proofs
            proofs[proof] = dict(start=i, refs=[])
        elif line.startswith(r"\end{proof}"):
            proofs[proof]["end"] = i
            proof = None
        elif proof:
            for ref in re.findall(r"\\(?:[cC]ref|labelcref|eqref)\*?\{([^}]+)\}", line):
                proofs[proof]["refs"].extend(s.strip() for s in ref.split(","))
    assert len(proofs) == 33 and len(labels) == 141
    assert set(proofs) == {k for k, v in labels.items() if v["kind"] != "equation"}
    for item in proofs.values():
        item["refs"] = sorted(set(item["refs"]))
    return dict(labels=labels, proofs=proofs)


if __name__ == "__main__":
    print(json.dumps(extract(sys.argv[1]), ensure_ascii=False, indent=2))

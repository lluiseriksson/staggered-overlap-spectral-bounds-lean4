"""Strict axiom gate for StaggeredOverlap15 (Lean 4.36.0 pure-Init).

Verifies that all 24 audited theorems in AuditAxioms.lean depend at most on
{propext, Quot.sound} (zero sorryAx, zero Classical.choice, zero Lean.ofReduceBool,
zero Lean.trustCompiler).
"""

import re
import subprocess
import sys

ALLOWED = {"propext", "Quot.sound"}


def main() -> int:
    proc = subprocess.run(
        ["lake", "env", "lean", "-DwarningAsError=true", "AuditAxioms.lean"],
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        print("AuditAxioms.lean failed:", proc.stderr, proc.stdout, file=sys.stderr)
        return proc.returncode

    lines = [ln.strip() for ln in proc.stdout.splitlines() if ln.strip()]
    checked = 0
    for ln in lines:
        m_none = re.match(r"^'([^']+)' does not depend on any axioms$", ln)
        if m_none:
            checked += 1
            continue
        m_some = re.match(r"^'([^']+)' depends on axioms: \[([^\]]+)\]$", ln)
        if m_some:
            thm = m_some.group(1)
            axs = {a.strip() for a in m_some.group(2).split(",") if a.strip()}
            bad = axs - ALLOWED
            if bad:
                print(f"FORBIDDEN AXIOMS in {thm}: {sorted(bad)}", file=sys.stderr)
                return 1
            checked += 1
            continue
        print(f"Unexpected AuditAxioms output line: {ln}", file=sys.stderr)
        return 1

    if checked != 24:
        print(f"Expected 24 audited theorems, got {checked}", file=sys.stderr)
        return 1

    print(
        f"AXIOM AUDIT PASS: {checked}/24 theorems strictly within {sorted(ALLOWED)} "
        "(0 sorry, 0 Classical.choice, 0 native_decide)"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

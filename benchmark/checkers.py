"""
The proof checkers the benchmark uses: drat-trim for DRAT proofs (failed paths), lrat-trim for
LRAT proofs (resolution refutation). Shared by random-k-sat.py, which checks each proof as soon
as it's written, and visualize-benchmarks.py, which can check a run's kept proofs again.
"""

import os
import re
import subprocess
import time
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent


def find_drat_trim():
    """DRAT_TRIM env var, else <repo>/bin/drat-trim, else drat-trim on PATH."""
    if os.environ.get("DRAT_TRIM"):
        return os.environ["DRAT_TRIM"]
    candidate = REPO / "bin" / "drat-trim"
    if candidate.exists():
        return str(candidate)
    from shutil import which
    return which("drat-trim")


def find_lrat_trim():
    """LRAT_TRIM env var, else <repo>/bin/lrat-trim, else lrat-trim on PATH."""
    if os.environ.get("LRAT_TRIM"):
        return os.environ["LRAT_TRIM"]
    candidate = REPO / "bin" / "lrat-trim"
    if candidate.exists():
        return str(candidate)
    from shutil import which
    return which("lrat-trim")


_LEMMAS_RE = re.compile(r"^c (\d+) of (\d+) lemmas in core")
_LRAT_CORE_RE = re.compile(r"^c trimmed (\d+) added clauses in original proof to (\d+) clauses")


def drat_trim_check(cnf_path, proof_path, drat_trim, timeout=60, trimmed_path=None):
    """Check one proof with drat-trim.

    verdict      VERIFIED, TIMEOUT (ran out of checking time) or FAILED (anything else,
                 including a crash: drat-trim can segfault on bad proofs)
    check_s      wall-clock checking time
    core_lemmas  lemmas drat-trim needed (= trimmed proof length)

    With `trimmed_path`, drat-trim writes the trimmed proof there (-l). It's kept only if
    the proof verified: otherwise it would be partial.
    """
    command = [drat_trim, str(cnf_path), str(proof_path), "-t", str(int(timeout))]
    if trimmed_path is not None:
        trimmed_path.parent.mkdir(parents=True, exist_ok=True)
        trimmed_path.unlink(missing_ok=True)   # from an earlier --verify
        command += ["-l", str(trimmed_path)]
    start = time.perf_counter()
    try:
        proc = subprocess.run(command, capture_output=True, timeout=timeout + 5)
    except subprocess.TimeoutExpired:
        if trimmed_path is not None:
            trimmed_path.unlink(missing_ok=True)
        return {"verdict": "TIMEOUT", "check_s": timeout, "core_lemmas": None}
    elapsed = time.perf_counter() - start
    out = proc.stdout.decode(errors="replace").replace("\r", "\n")
    status = next((l for l in out.splitlines() if l.startswith("s ")), None)
    if status == "s VERIFIED" and proc.returncode == 0:
        verdict = "VERIFIED"
    elif status == "s TIMEOUT":
        verdict = "TIMEOUT"
    else:
        verdict = "FAILED"
    core = next((int(mt.group(1)) for l in out.splitlines() if (mt := _LEMMAS_RE.match(l))), None)
    if trimmed_path is not None and verdict != "VERIFIED":
        trimmed_path.unlink(missing_ok=True)
    return {"verdict": verdict, "check_s": round(elapsed, 4),
            "core_lemmas": core if verdict == "VERIFIED" else None}


def lrat_trim_check(cnf_path, proof_path, lrat_trim, timeout=60, trimmed_path=None):
    """Check one LRAT proof with lrat-trim, the counterpart of drat_trim_check (same results).

    lrat-trim checks the proof and, given an output file, writes it trimmed (in ASCII), in the
    one call that is timed. It exits with 20 once it has checked the empty clause, after
    "s VERIFIED". It has no time limit of its own, so the process is stopped at `timeout`.
    core_lemmas is how many of the proof's added clauses the trimmed proof keeps.
    """
    command = [lrat_trim, "--ascii", str(cnf_path), str(proof_path)]
    if trimmed_path is not None:
        trimmed_path.parent.mkdir(parents=True, exist_ok=True)
        trimmed_path.unlink(missing_ok=True)   # from an earlier --verify
        command.append(str(trimmed_path))
    start = time.perf_counter()
    try:
        proc = subprocess.run(command, capture_output=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        if trimmed_path is not None:
            trimmed_path.unlink(missing_ok=True)
        return {"verdict": "TIMEOUT", "check_s": timeout, "core_lemmas": None}
    elapsed = time.perf_counter() - start
    out = proc.stdout.decode(errors="replace")
    verified = proc.returncode == 20 and any(l == "s VERIFIED" for l in out.splitlines())
    verdict = "VERIFIED" if verified else "FAILED"
    core = next((int(mt.group(2)) for l in out.splitlines() if (mt := _LRAT_CORE_RE.match(l))), None)
    if trimmed_path is not None and verdict != "VERIFIED":
        trimmed_path.unlink(missing_ok=True)
    return {"verdict": verdict, "check_s": round(elapsed, 4),
            "core_lemmas": core if verdict == "VERIFIED" else None}

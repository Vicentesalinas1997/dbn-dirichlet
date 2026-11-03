"""Small shared utilities for the reader reproduction entry point."""
from datetime import datetime, timezone
import hashlib
from pathlib import Path
import subprocess
import time


def now() -> str:
    return datetime.now(timezone.utc).isoformat()


def sha256(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(chunk)
    return h.hexdigest()


def require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def run_sampled_command(command: list[str], cwd: Path, env: dict[str, str], log: Path):
    """Run one verifier and sample its process RSS every 0.5 seconds (KiB)."""
    started = time.monotonic()
    peak_rss_kib = 0
    samples = 0
    with log.open("x", encoding="utf-8") as stream:
        process = subprocess.Popen(command, cwd=cwd, env=env, stdout=stream,
                                   stderr=subprocess.STDOUT)
        while True:
            sample = subprocess.run(["ps", "-o", "rss=", "-p", str(process.pid)],
                                    capture_output=True, text=True, check=False)
            if sample.returncode == 0:
                try:
                    peak_rss_kib = max(peak_rss_kib, int(sample.stdout.strip()))
                    samples += 1
                except ValueError:
                    pass
            returncode = process.poll()
            if returncode is not None:
                break
            time.sleep(0.5)
        returncode = process.wait()
    return returncode, round(time.monotonic() - started, 3), peak_rss_kib or None, samples

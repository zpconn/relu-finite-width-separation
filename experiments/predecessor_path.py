"""Locate the published layer-rate-bias data used by the numerical comparisons."""
import os
from pathlib import Path


def predecessor_checkout(explicit=None):
    configured = explicit if explicit is not None else os.environ.get("CIRCLE_PREDECESSOR")
    if configured:
        candidates = [Path(configured).expanduser().resolve()]
    else:
        siblings = Path(__file__).resolve().parents[2]
        candidates = [
            siblings / "white-box-undetectable-structure" / "release" / "layer-rate-bias",
            siblings / "layer-rate-bias",
        ]
    for checkout in candidates:
        if (checkout / "layer-rates" / "width-runs.csv").is_file():
            return checkout
    searched = ", ".join(str(path) for path in candidates)
    raise FileNotFoundError(
        f"Missing layer-rates/width-runs.csv in {searched}. "
        "Set CIRCLE_PREDECESSOR to the layer-rate-bias checkout."
    )

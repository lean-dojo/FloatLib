#!/usr/bin/env python3
"""Draw public binary addition, its selected kernel, and the two refinement steps.

The call is executable. The word equality follows from the backend certificate;
the real equation also needs conventional IEEE encoding and a finite result.
See Backend.Certified and Model.toReal_add_eq_roundAt.
"""
from __future__ import annotations

import argparse
from pathlib import Path

import figstyle as fs
from matplotlib.patches import FancyArrowPatch

OUT_NAME = "ch05-runtime-proof-split.png"


def operation(ax, x, y, width, name, role):
    fs.box(ax, x, y, width, 1.0)
    ax.text(x + width / 2, y + 0.66, name, ha="center", va="center", fontsize=fs.SIZE_LABEL,
            family=fs.MONO)
    ax.text(x + width / 2, y + 0.30, role, ha="center", va="center", fontsize=fs.SIZE_TICK,
            color=fs.MUTED)


def connector(ax, start, end, *, proof=False):
    ax.add_patch(FancyArrowPatch(
        start, end, arrowstyle="-|>", mutation_scale=11, shrinkA=2, shrinkB=2,
        linewidth=fs.LW_REF, linestyle="--" if proof else "-", color=fs.INK,
    ))


def build_figure(mobile: bool = False):
    fs.setup()
    width, height = (fs.MOBILE_WIDTH, 6.4) if mobile else (fs.WIDTH, 3.3)
    fig = fs.plt.figure(figsize=(width, height))
    ax = fs.diagram_axes(fig, (0, width), (0, height))
    labels = [
        ("x + y", "public binary addition"),
        ("run x y", "selected word kernel"),
        ("spec x y", "same encoded result"),
        ("roundAt (a + b)", "real value for a finite IEEE sum"),
    ]
    if mobile:
        positions = [(0.2, y) for y in (5.25, 3.55, 1.85, 0.15)]
        box_width = width - 0.4
        for i in range(3):
            connector(ax, (width / 2, positions[i][1]),
                      (width / 2, positions[i + 1][1] + 1), proof=i > 0)
    else:
        box_width = 3.45
        positions = [(0.25, 2.12), (5.30, 2.12), (5.30, 0.16), (0.25, 0.16)]
        connector(ax, (3.70, 2.62), (5.30, 2.62))
        connector(ax, (7.025, 2.12), (7.025, 1.16), proof=True)
        connector(ax, (5.30, 0.66), (3.70, 0.66), proof=True)
    for (x, y), (name, role) in zip(positions, labels):
        operation(ax, x, y, box_width, name, role)
    return fig


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    target = args.out or fs.ASSETS / OUT_NAME
    for mobile in (False, True):
        path = fs.mobile_path(target) if mobile else target
        print(f"wrote {fs.save(build_figure(mobile), OUT_NAME, path)}")


if __name__ == "__main__":
    main()

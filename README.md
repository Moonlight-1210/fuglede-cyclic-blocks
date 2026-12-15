# Fourier blocks and digit compression in cyclic spectral pairs

Research in progress on the spectral-to-tiling direction of Fuglede's conjecture. **The general one-dimensional problem remains open in this project.** Results here concern finite cyclic groups. The repository includes AI-assisted proofs and notes. No peer review or priority claim is implied.

## Checked paths from cyclic row orthogonality

| Topic | Lean entry point | Mathematical notes |
| --- | --- | --- |
| Mask rigidity, partial isometries, rank loss, determinant factors and the simultaneous deletion criterion for an odd prime | [cyclic_reduction](Lean/FugledeBlocksTheorem.lean), [rank_loss](Lean/FugledeBlocksLoss.lean) | [Blocks](Manuscripts/Blocks.md) |
| Total valuation budget, at most one active position when the cardinality is below the prime squared, and short spectral tests | [short_trials](Lean/FugledeDigitsEnd.lean), [odd_project](Lean/FugledeDigitsOdd.lean) | [Digits](Manuscripts/Digits.md) |
| A single adaptive choice of shifts and a tiling lift for a fixed transverse factor | [one_witness](Lean/FugledeWitness.lean), [product_lift](Lean/FugledeProduct.lean) | [Reflection](Manuscripts/Reflection.md) |
| A common complement for translated rectangular layers, including a certified pair of orthogonal rows that cannot be extended | [translated_layers](Lean/FugledeThreeTranslates.lean), [no_extension](Lean/FugledeThreeExample.lean) | [Three](Manuscripts/Three.md) |
| Common complements for sums of masks with an admissible window and a prime-power transversal | [intersection](Lean/FugledeWindow.lean), [power_intersection](Lean/FugledeWindowPower.lean) | [Windows](Manuscripts/Windows.md) |

The hypotheses in each statement matter. A tiling after an arbitrary digit compression alone does not imply a tiling before compression. The broader three-prime transversal argument has additional conditions and its verification status is detailed in the notes. The [literature audit](Manuscripts/Literature.md) includes recent common-complement proofs for cardinality pqr and the overlap of the elementary cofactor test.

## Reproduction

[Verification.txt](Verification.txt) records source SHA-256 digests and selected axiom reports from local Lean 4.33.1 checks with the pinned Mathlib checkout. The archive uses the exact source bytes checked on Windows. Rebuild on a POSIX machine with elan, Git and Python 3.10+ using

~~~sh
lake update
lake exe cache get
python3 verify.py
~~~

The portable wrapper is provided for convenience. The recorded checks used the local prebuilt dependency tree and the Lean executable directly. No other Fuglede proof repository is imported.

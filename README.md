# Fourier blocks and digit compression in cyclic spectral pairs

Research in progress on the spectral-to-tiling direction of Fuglede's conjecture. **The general one-dimensional problem is open in this project.** The statements here concern finite cyclic groups. The repository includes AI-assisted proofs and mathematical notes. No peer review or priority claim is implied.

## What is checked

- The Hadamard mask theorem in a complex star algebra, its partial-isometry normal form and finite matrix determinant are in [Blocks](Lean/FugledeBlocks.lean), [Form](Lean/FugledeBlocksForm.lean) and [Factor](Lean/FugledeBlocksFactor.lean).
- [Cyclic](Lean/FugledeCyclic.lean) and [Edge](Lean/FugledeEdge.lean) derive restricted orthogonality and the first crossing identity using actual character sums.
- [Digits](Lean/FugledeDigitsTheorem.lean) proves simultaneous digit selection from a determinant shape. [CM](Lean/FugledeDigitsCM.lean) handles reflection of specified pure and mixed tests. The hypotheses of each theorem matter. In particular a tiling after an arbitrary nonlinear compression alone does not justify lifting.
- [Three](Lean/FugledeThree.lean) and [ThreeFourier](Lean/FugledeThreeFourier.lean) develop conditional three-prime packing and local capacity tests.

See the [literature audit](Manuscripts/Literature.md) for prior results, including the recent common-complement proofs for cardinality pqr and the overlap of the elementary cofactor test. Files are independent Lean modules with explicit local imports. The first checkpoint does not yet join all steps into one theorem.

## Reproduction

[Verification.txt](Verification.txt) records source SHA-256 digests and selected axiom reports from local Lean 4.33.1 checks with the pinned Mathlib checkout. The source archive uses the exact bytes checked on Windows. To rebuild on a POSIX machine with elan, Git and Python 3.10+ run

~~~sh
lake update
lake exe cache get
python3 verify.py
~~~

The portable wrapper is provided for convenience. The recorded checks used the local prebuilt dependency tree and the Lean executable directly. No other Fuglede proof repository is imported.

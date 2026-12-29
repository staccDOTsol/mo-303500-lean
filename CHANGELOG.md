# Changelog

## 2026-12-29

- Initial public release of `MO303500.lean` (standalone zero-import Lean `4.37.1` companion formalization for MathOverflow 303500 / `google-deepmind/formal-conjectures#12771`).
- Verified 4 headline theorems strictly under `[propext, Classical.choice, Quot.sound]`: `cyclicCube_hasLatinTransversal` (all `n : Nat`), `xorCube_hasLatinTransversal` (all `k : Nat`), `order_one_hasLatinTransversal`, and `order_two_hasLatinTransversal`.
- Documented benign docstring note (`cyclicCube`/`xorCube` typed as `LatinCube`) while preserving the audited `.lean` file byte-for-byte.
- Added MIT `LICENSE`, `.github/FUNDING.yml`, `README.md`, and `SHA256SUMS.txt`.

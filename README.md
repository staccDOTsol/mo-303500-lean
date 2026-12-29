> Support independent formalization work (one-time or monthly): https://github.com/sponsors/staccDOTsol

# mo-303500-lean

Standalone zero-import Lean `4.37.1` companion formalization for MathOverflow 303500 (`google-deepmind/formal-conjectures#12771`: does every `n x n x n` Latin cube contain a Latin transversal?).

Author: `@staccoverflow` (https://x.com/staccoverflow)

## Verified Theorems (`namespace Mathoverflow303500`)

All 4 headline theorems depend strictly on `[propext, Classical.choice, Quot.sound]` (zero imports, zero `sorry`, zero `native_decide`, zero `set_option`):

- `cyclicCube_hasLatinTransversal`: for **ALL** `n : Nat` (even, odd, and multiples of 3 alike), the cyclic Latin cube `(i + j + k) % n` has a Latin transversal via `sigma i = i` and `tau i = (n - i) % n`.
- `xorCube_hasLatinTransversal`: for **ALL** `k : Nat`, the `2^k x 2^k x 2^k` bitwise-XOR Latin cube `(i ^^^ j ^^^ m)` has the main diagonal as a Latin transversal.
- `order_one_hasLatinTransversal`: every `1 x 1 x 1` Latin cube has a Latin transversal.
- `order_two_hasLatinTransversal`: every `2 x 2 x 2` Latin cube has the main diagonal as a Latin transversal (parity forces `L 0 0 0 != L 1 1 1`).

Note on docstrings: header lines 18/22 refer to `cyclicCube_isLatinCube` / `xorCube_isLatinCube`, which are packaged directly as the definitions `cyclicCube : LatinCube n` and `xorCube : LatinCube (2 ^ k)`. Lines 221-224 contain trailing `#print axioms` statements. The `.lean` file is kept byte-for-byte identical to the audited SHA256.

## Contents

- `MO303500.lean` (`226` lines, `10,408` bytes, SHA256 `9cbd565f65d84b8371dca8bd02bc5669906b06c65377c150e223e1f309e16705`)
- `LICENSE` (MIT)
- `CHANGELOG.md`
- `.github/FUNDING.yml`
- `SHA256SUMS.txt`

## Verification

```sh
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false MO303500.lean
shasum -a 256 -c SHA256SUMS.txt
```

The full conjecture (arbitrary Latin cubes of order `n >= 3`) remains open.

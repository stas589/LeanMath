# LeanMath research

Mathematical research notes, Lean proofs, and reproducible finite computations.

* [Stable matching theorems in Lean](research/test-002/StableCuts.md)
* [Dyadic invariance proof](research/test-002/dyadic-invariance.md)
* [XOR profile enumeration and reproduction commands](research/test-002/result.md)
* [Catch-Up opening classifications and reproduction commands](research/test-001/result.md)

With Lean 4.36.0 and the pinned Mathlib dependencies installed, run from the root:

```sh
lake env lean research/test-002/StableCuts.lean
```

The Lean file checks four theorems and prints their axioms. The dyadic invariance proof is a separate mathematical note. The unrestricted Irving–Leather and Catch-Up conjectures remain open.

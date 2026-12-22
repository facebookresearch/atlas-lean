/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Fin

/-!
# Encoding folded long-code queries

Håstad's long-code test on an edge with projection `π : Fin n → Fin m` reads a folded table on
`Fin n → Bool` and one on `Fin m → Bool`. This file fixes the encoding used to write the test as
equations on numbered table entries.

* `cube n` numbers the `2 ^ n` points of `Fin n → Bool`.
* A point `x` with `n ≥ 1` is folded to its representative `i ↦ x i ⊕ x 0` (which has a `false`
  zeroth coordinate); `foldIndex x < 2 ^ (n - 1)` numbers the representative by its remaining
  coordinates and `foldSign x = x 0` records which of `x` and its complement it is.
* `flipWeight p q z = ∏ i, (z i ? p : q - p)` is `q ^ n` times the probability of the flip mask
  `z` when each coordinate flips independently with probability `p / q`.
* `noisyQuery π u y z` is the third query `i ↦ (u i == y (π i)) != z i`.
* `localBlock` lists, with multiplicity `flipWeight p q z`, the equation of one test.

## References

* [J. Håstad, *Some optimal inapproximability results* (§2.5, Definition 2.31)][hastad2001optimal]:
  folding.
* [J. Håstad, *Some optimal inapproximability results* (§5, Theorem 5.4)][hastad2001optimal]: the
  test.
-/

@[expose] public section

namespace Cslib.Complexity.Hastad.LongCode

/-- **Numbering of the Boolean cube.** The bijection `(Fin n → Bool) ≃ Fin (2 ^ n)` sending `x` to
`∑ i, [x i] 2 ^ i`, where `[b]` is `1` for `true` and `0` for `false`. -/
def cube (n : ℕ) : (Fin n → Bool) ≃ Fin (2 ^ n) :=
  (Equiv.piCongrRight fun _ => finTwoEquiv.symm).trans finFunctionFinEquiv

/-- **Folding sign.** For `x : Fin n → Bool`, the zeroth coordinate `x 0` when `n ≥ 1`, and `false`
when `n = 0`. -/
def foldSign {n : ℕ} (x : Fin n → Bool) : Bool := if h : 0 < n then x ⟨0, h⟩ else false

/-- **Folding index.** For `x : Fin n → Bool`, the number `cube (n - 1) r < 2 ^ (n - 1)` of the
tail `r i = x (i + 1) ⊕ foldSign x` of its folded representative. A point and its complement have
the same index. -/
def foldIndex {n : ℕ} (x : Fin n → Bool) : ℕ :=
  cube (n - 1) (fun i => x ⟨i.1 + 1, by omega⟩ ^^ foldSign x)

/-- **Weight of a flip mask.** For `z : Fin n → Bool`, `∏ i, w (z i)` with `w true = p` and
`w false = q - p`; for `p ≤ q` this is `q ^ n` times the probability of `z` when each coordinate
is `true` independently with probability `p / q`. -/
def flipWeight (p q : ℕ) {n : ℕ} (z : Fin n → Bool) : ℕ := ∏ i, if z i then p else q - p

/-- **Third query of Håstad's test.** For `π : Fin n → Fin m`, queries `u : Fin n → Bool`,
`y : Fin m → Bool` and a flip mask `z`, the point `i ↦ (u i == y (π i)) != z i`: in the
`±1` notation with `true = 1`, the product `u · (y ∘ π)` with the coordinates in `z` negated. -/
def noisyQuery {n m : ℕ} (π : Fin n → Fin m) (u : Fin n → Bool) (y : Fin m → Bool)
    (z : Fin n → Bool) : Fin n → Bool :=
  fun i => (u i == y (π i)) != z i

/-- **Equations of one test.** For queries `y`, `u`, flip mask `z` and `v = noisyQuery π u y z`:
the empty list if `foldIndex u = foldIndex v`, and otherwise `flipWeight p q z` copies of
`(foldIndex y, foldIndex u, foldIndex v, !(foldSign y ⊕ foldSign u ⊕ foldSign v))`, which reads
`A[foldIndex y] ⊕ B[foldIndex u] ⊕ B[foldIndex v] = !(foldSign y ⊕ foldSign u ⊕ foldSign v)`. -/
def localBlock (p q : ℕ) {n m : ℕ} (π : Fin n → Fin m) (y : Fin m → Bool) (u z : Fin n → Bool) :
    List (ℕ × ℕ × ℕ × Bool) :=
  if foldIndex u = foldIndex (noisyQuery π u y z) then [] else
    List.replicate (flipWeight p q z) (foldIndex y, foldIndex u, foldIndex (noisyQuery π u y z),
      !(foldSign y ^^ foldSign u ^^ foldSign (noisyQuery π u y z)))

end Cslib.Complexity.Hastad.LongCode

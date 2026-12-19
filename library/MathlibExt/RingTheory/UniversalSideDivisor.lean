/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.IsField
public import Mathlib.Algebra.GroupWithZero.Divisibility
import Mathlib.Data.Nat.Find

/-!
# Universal side divisors in classical Euclidean domains

In an integral domain that is not a field, take a nonzero nonunit minimizing the given
`ℕ`-valued Euclidean function on nonzero nonunits. The division property alone suffices
for every residue class modulo this element to be represented by zero or a unit of the domain.

## References

* Keith Conrad, [*Remarks about Euclidean domains*](https://kconrad.math.uconn.edu/blurbs/ringtheory/euclideanrk.pdf),
  Definition 1.2 (the division property), Theorem 5.18 and Remark 5.21 (universal side divisors).
-/

public section

namespace MathlibExt.RingTheory

/-- **Existence of a universal side divisor.** Let `R` be an integral domain that is not a
field, and let `d` be a natural-valued function on its nonzero elements. Suppose division by
any nonzero `b` writes every `x` as `b * q + r`, with `d r < d b` whenever `r ≠ 0`.
Then there is a nonzero nonunit `a` such that for every `x` there is a zero or a unit `u`
with `a ∣ x - u`. Every nonzero nonunit minimizing `d` on the nonzero nonunits has that
property. There is no value of `d` at zero and no multiplicative monotonicity assumption.
See Keith Conrad, *Remarks about Euclidean domains*, Definition 1.2, Theorem 5.18,
and Remark 5.21. -/
theorem exists_universal_side_divisor_of_euclidean_function {R : Type*} [CommRing R] [IsDomain R]
    (hR : ¬ IsField R) (d : {a : R // a ≠ 0} → ℕ)
    (hdiv : ∀ (x b : R) (hb : b ≠ 0),
      ∃ q r : R, x = b * q + r ∧ ∀ hr : r ≠ 0, d ⟨r, hr⟩ < d ⟨b, hb⟩) :
    let side := fun a : R => ∀ x : R, ∃ u : R, (u = 0 ∨ IsUnit u) ∧ a ∣ x - u
    (∃ a : R, a ≠ 0 ∧ ¬ IsUnit a ∧ side a) ∧
      (∀ (a : R) (ha : a ≠ 0), ¬ IsUnit a →
        (∀ (b : R) (hb : b ≠ 0), ¬ IsUnit b → d ⟨a, ha⟩ ≤ d ⟨b, hb⟩) → side a) := by
  classical
  dsimp only
  have hside (a : R) (ha : a ≠ 0)
      (hmin : ∀ (b : R) (hb : b ≠ 0), ¬ IsUnit b → d ⟨a, ha⟩ ≤ d ⟨b, hb⟩)
      (x : R) : ∃ u : R, (u = 0 ∨ IsUnit u) ∧ a ∣ x - u := by
    obtain ⟨q, r, hx, hr⟩ := hdiv x a ha
    refine ⟨r, or_iff_not_imp_left.mpr ?_, q, sub_eq_of_eq_add hx⟩
    intro hr0
    by_contra hru
    exact (not_lt_of_ge (hmin r hr0 hru)) (hr hr0)
  have hnonunit : ∃ a : {a : R // a ≠ 0}, ¬ IsUnit (a : R) := by
    by_contra! h
    exact hR ⟨⟨0, 1, zero_ne_one⟩, mul_comm, fun ha => isUnit_iff_exists_inv.mp (h ⟨_, ha⟩)⟩
  let p (n : ℕ) := ∃ a : {a : R // a ≠ 0}, ¬ IsUnit (a : R) ∧ d a = n
  have hp : ∃ n, p n := by
    obtain ⟨a, ha⟩ := hnonunit
    exact ⟨d a, a, ha, rfl⟩
  obtain ⟨a, ha, hda⟩ := Nat.find_spec hp
  refine ⟨⟨a, a.property, ha, hside a a.property ?_⟩, fun a ha _ => hside a ha⟩
  intro b hb hbu
  rw [hda]
  exact Nat.find_min' hp ⟨⟨b, hb⟩, hbu, rfl⟩

end MathlibExt.RingTheory

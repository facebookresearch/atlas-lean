/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Random.LocalitySensitiveHashing
public import Mathlib.InformationTheory.Hamming
public import Mathlib.MeasureTheory.MeasurableSpace.Instances

/-!
# Bit sampling for Hamming distance

Bit sampling hashes a word `x : Fin n → α` of length `n ≥ 1` by its letter `x i` at a
coordinate `i` drawn uniformly from `Fin n`. Two words collide exactly when the coordinate is
one of the `n - d_H(x, y)` positions where they agree, so their collision probability is
`1 - d_H(x, y) / n`, for any alphabet. When the alphabet is finite, so that the hashes take
values in a finite type, bit sampling is therefore `(r₁, r₂, 1 - r₁ / n, 1 - r₂ / n)`-sensitive
for the Hamming distance whenever `r₁ < r₂`.

## References

* [P. Indyk and R. Motwani, *Approximate nearest neighbors: towards removing the curse of
  dimensionality* (§4.2, Proposition 4, p. 610)][indyk1998approximate], for binary words and
  `r₂ = r (1 + ε)`.
-/

public section

namespace Cslib.Algorithms.Lean.LocalitySensitiveHashing

open MeasureTheory ProbabilityTheory

variable {α : Type*} [DecidableEq α] {n : ℕ} [NeZero n]

/-- The uniform coordinate picks a position where two words agree with probability
`1 - d_H(x, y) / n`. -/
private theorem bitSampling_collision (x y : Fin n → α) :
    (uniformOn (Set.univ : Set (Fin n)) {i | x i = y i}).toReal =
      1 - (hammingDist x y : ℝ) / n := by
  have hs : {i | x i = y i} =
      ((Finset.univ.filter fun i => x i = y i : Finset (Fin n)) : Set (Fin n)) := by
    ext; simp
  have hc : (Finset.univ.filter fun i => x i = y i).card + hammingDist x y = n := by
    simpa [hammingDist] using
      Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => x i = y i)
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [uniformOn_univ, hs, Measure.count_apply_finset, Fintype.card_fin, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, eq_sub_iff_add_eq, ← add_div,
    div_eq_one_iff_eq hn]
  exact_mod_cast hc

/-- **Bit sampling is locality sensitive for Hamming distance.** For words `x y : Fin n → α`
of length `n ≥ 1` over any alphabet `α`, hash a word by its letter at a coordinate drawn
uniformly from `Fin n`. Then `x` and `y` collide with probability exactly
`1 - d_H(x, y) / n`, where `d_H` is the Hamming distance. Hence, when `α` is finite (the
definition of a locality-sensitive family asks for hash values in a finite type), bit sampling
is `(r₁, r₂, 1 - r₁ / n, 1 - r₂ / n)`-sensitive for the Hamming distance for all real
`r₁ < r₂`. The seed space `Fin n` has its discrete measurable structure.

Source: [P. Indyk and R. Motwani, *Approximate nearest neighbors: towards removing the curse
of dimensionality* (§4.2, Proposition 4, p. 610)][indyk1998approximate].
The source states the sensitivity for binary words with `r₂ = r (1 + ε)`, `r, ε > 0`; the
exact collision law, other alphabets and arbitrary `r₁ < r₂` are derived here. -/
theorem isLocalitySensitive_bitSampling :
    (∀ x y : Fin n → α,
      (uniformOn (Set.univ : Set (Fin n)) {i | x i = y i}).toReal =
        1 - (hammingDist x y : ℝ) / n) ∧
    ∀ [Finite α] {r₁ r₂ : ℝ}, r₁ < r₂ →
      IsLocalitySensitive (fun x y : Fin n → α => (hammingDist x y : ℝ))
        (uniformOn (Set.univ : Set (Fin n))) (fun i x => x i) r₁ r₂
        (1 - r₁ / n) (1 - r₂ / n) := by
  refine ⟨bitSampling_collision, fun {_} r₁ r₂ h₁₂ => ?_⟩
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  rw [isLocalitySensitive_iff]
  refine ⟨h₁₂, fun _ _ => MeasurableSpace.measurableSet_top, fun x y h => ?_, fun x y h => ?_⟩ <;>
    rw [bitSampling_collision x y] <;>
    linarith [div_le_div_of_nonneg_right h hn.le]

end Cslib.Algorithms.Lean.LocalitySensitiveHashing

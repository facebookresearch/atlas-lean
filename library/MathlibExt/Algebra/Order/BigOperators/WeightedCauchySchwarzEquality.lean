/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Star.Real

/-!
# Equality in a weighted Cauchy–Schwarz inequality

For sub-probability weights `η > 0` (`∑ η ≤ 1`) and a nonzero vector `a`,
`(∑ |aᵢ|)² ≤ ∑ aᵢ² / ηᵢ`, with equality if and only if `ηᵢ = |aᵢ| / ∑ⱼ |aⱼ|` for every `i` (in
which case `∑ η = 1`). The usual statement for probability weights (`∑ η = 1`) is the special case.
The inequality is Sedrakyan's lemma (`Finset.sq_sum_div_le_sum_sq_div`) combined with `∑ η ≤ 1`; the
equality case follows from `∑ ηᵢ (|aᵢ|/ηᵢ - S)² = ∑ aᵢ²/ηᵢ - 2S² + S² ∑ ηᵢ` with `S = ∑ |aᵢ|`.
-/

@[expose] public section

namespace Finset

/-- For sub-probability weights `η > 0` (`∑ η ≤ 1`) and `a ≠ 0`, `(∑ |aᵢ|)² ≤ ∑ aᵢ² / ηᵢ`, with
equality iff `ηᵢ = |aᵢ| / ∑ⱼ |aⱼ|` for every `i` (which forces `∑ η = 1`). The probability-weight
case `∑ η = 1` is the special case. -/
theorem sq_sum_abs_le_sum_sq_div_and_eq_iff {n : ℕ} (a η : Fin n → ℝ)
    (hη : ∀ i, η i > 0)
    (hηsum : ∑ i, η i ≤ 1)
    (hS : ∑ i, |a i| > 0) :
    (∑ i, |a i|) ^ 2 ≤ ∑ i, (a i) ^ 2 / η i ∧
      ((∑ i, (a i) ^ 2 / η i = (∑ i, |a i|) ^ 2) ↔
        ∀ i, η i = |a i| / ∑ j, |a j|) := by
  let S : ℝ := ∑ i, |a i|
  have hS' : S > 0 := by
    simpa [S] using hS
  have hid :
      (∑ i, (|a i| - S * η i) ^ 2 / η i) =
        (∑ i, (a i) ^ 2 / η i) - 2 * S * S + S ^ 2 * (∑ i, η i) := by
    calc
      (∑ i, (|a i| - S * η i) ^ 2 / η i) =
          ∑ i, ((a i) ^ 2 / η i - 2 * S * |a i| + S ^ 2 * η i) := by
            apply Finset.sum_congr rfl
            intro i hi
            have hne : η i ≠ 0 := ne_of_gt (hη i)
            field_simp [hne]
            nlinarith [sq_abs (a i)]
      _ =
          (∑ i, (a i) ^ 2 / η i) -
            2 * S * (∑ i, |a i|) + S ^ 2 * (∑ i, η i) := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum]
      _ = (∑ i, (a i) ^ 2 / η i) - 2 * S * S + S ^ 2 * (∑ i, η i) := rfl
  have hgap : 0 ≤ S ^ 2 * (1 - ∑ i, η i) := mul_nonneg (sq_nonneg S) (sub_nonneg.2 hηsum)
  have hnonneg :
      0 ≤ ∑ i, (|a i| - S * η i) ^ 2 / η i := by
    apply Finset.sum_nonneg
    intro i hi
    exact div_nonneg (sq_nonneg _) (le_of_lt (hη i))
  change
    S ^ 2 ≤ ∑ i, (a i) ^ 2 / η i ∧
      ((∑ i, (a i) ^ 2 / η i = S ^ 2) ↔
        ∀ i, η i = |a i| / S)
  constructor
  · nlinarith [hid, hnonneg, hgap]
  · constructor
    · intro heq
      have hsumzero :
          (∑ i, (|a i| - S * η i) ^ 2 / η i) = 0 := by
        calc
          (∑ i, (|a i| - S * η i) ^ 2 / η i) =
              (∑ i, (a i) ^ 2 / η i) - 2 * S * S + S ^ 2 * (∑ i, η i) := hid
          _ = 0 := by
            rw [heq]
            apply le_antisymm
            · nlinarith [hgap]
            · nlinarith [hid, hnonneg, heq]
      have htermzero :
          ∀ i ∈ (Finset.univ : Finset (Fin n)),
            (|a i| - S * η i) ^ 2 / η i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg
          (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) =>
            div_nonneg (sq_nonneg _) (le_of_lt (hη i)))).mp hsumzero
      intro i
      have hz :
          (|a i| - S * η i) ^ 2 / η i = 0 :=
        htermzero i (Finset.mem_univ i)
      have hsquare : (|a i| - S * η i) ^ 2 = 0 := by
        calc
          (|a i| - S * η i) ^ 2 =
              ((|a i| - S * η i) ^ 2 / η i) * η i := by
                field_simp [ne_of_gt (hη i)]
          _ = 0 := by rw [hz]; simp
      have hres : |a i| - S * η i = 0 := by
        nlinarith [hsquare, sq_nonneg (|a i| - S * η i)]
      apply (eq_div_iff (ne_of_gt hS')).2
      nlinarith
    · intro hopt
      have hres (i : Fin n) : |a i| - S * η i = 0 := by
        rw [hopt i]
        apply sub_eq_zero.mpr
        calc
          |a i| = (|a i| / S) * S := by
            symm
            exact div_mul_cancel₀ _ (ne_of_gt hS')
          _ = S * (|a i| / S) := by ring
      have hsumzero :
          (∑ i, (|a i| - S * η i) ^ 2 / η i) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        simp [hres i]
      have hP : ∑ i, η i = 1 := by
        simp_rw [hopt, div_eq_mul_inv]
        rw [← Finset.sum_mul]
        exact mul_inv_cancel₀ (ne_of_gt hS')
      rw [hP] at hid
      nlinarith [hid, hsumzero]

end Finset

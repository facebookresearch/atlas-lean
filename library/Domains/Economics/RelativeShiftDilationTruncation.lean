/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Relative shift, dilation and truncation of two productivity distributions

For a function `F₀ : ℝ → ℝ`, a dilation factor `D`, a shift `A` and a truncated
share `S`, the shift-dilation-truncation transform
`WantedExt.Economics.RelativeShiftDilationTruncationWanted.shiftDilateTruncate`
sends `F₀` to `fun φ => max 0 ((F₀ ((φ - A) / D) - S) / (1 - S))`.
For `Di, Dj > 0` and `Si, Sj ∈ [0, 1)` with `Si ≠ Sj`, the distribution with the
larger truncated share is again a shift, a dilation and a left truncation of the
other, with parameters identified without knowing `F₀`; this is
`WantedExt.Economics.RelativeShiftDilationTruncationWanted.relativeShiftDilationTruncation`.

## Main results

* `WantedExt.Economics.RelativeShiftDilationTruncationWanted.shiftDilateTruncate`:
  the shift-dilation-truncation transform.
* `WantedExt.Economics.RelativeShiftDilationTruncationWanted.relativeShiftDilationTruncation`:
  for `Di, Dj > 0` and `Si, Sj ∈ [0, 1)` with `Si ≠ Sj`, the distribution with the
  larger truncated share is again a shift, a dilation and a left truncation of the
  other, with `D = Di / Dj`, `A = Ai - D * Aj` and `S = (Si - Sj) / (1 - Sj)`, or the
  reversed parameters when `Si < Sj`.

## References

* P.-P. Combes, G. Duranton, L. Gobillon, D. Puga and S. Roux, "The productivity
  advantages of large cities: distinguishing agglomeration from firm selection",
  _Econometrica_ 80(6):2543–2594, 2012, https://doi.org/10.3982/ECTA8442: Section 2, the
  distribution (13) of log productivity, and Section 3, Lemma 1 with equations (14)–(15)
  (proof in the paper's Appendix C). (Read in the published version.)
-/

namespace WantedExt.Economics.RelativeShiftDilationTruncationWanted

noncomputable def shiftDilateTruncate (F : ℝ → ℝ) (D A S : ℝ) : ℝ → ℝ :=
  fun φ => max 0 ((F ((φ - A) / D) - S) / (1 - S))

private theorem aux_arg_gt (φ Ai Aj Di Dj : ℝ) (hDi : Di ≠ 0) (hDj : Dj ≠ 0) :
    ((φ - (Ai - Di / Dj * Aj)) / (Di / Dj) - Aj) / Dj = (φ - Ai) / Di := by
  have hD : Di / Dj ≠ 0 := div_ne_zero hDi hDj
  field_simp
  ring

private theorem aux_arg_lt (φ Ai Aj Di Dj : ℝ) (hDi : Di ≠ 0) (hDj : Dj ≠ 0) :
    ((φ - (-(Ai - Di / Dj * Aj) / (Di / Dj))) / (1 / (Di / Dj)) - Ai) / Di
      = (φ - Aj) / Dj := by
  have hD : Di / Dj ≠ 0 := div_ne_zero hDi hDj
  have hD' : 1 / (Di / Dj) ≠ 0 := div_ne_zero one_ne_zero hD
  field_simp
  ring

private theorem aux_one_sub (Si Sj : ℝ) (hSj : (1 : ℝ) - Sj ≠ 0) :
    1 - (Si - Sj) / (1 - Sj) = (1 - Si) / (1 - Sj) := by
  field_simp
  ring

private theorem aux_truncate_gt (x Si Sj : ℝ) (hSi : (1 : ℝ) - Si ≠ 0)
    (hSj : (1 : ℝ) - Sj ≠ 0) :
    ((x - Sj) / (1 - Sj) - (Si - Sj) / (1 - Sj)) / (1 - (Si - Sj) / (1 - Sj))
      = (x - Si) / (1 - Si) := by
  have hsub : (x - Sj) / (1 - Sj) - (Si - Sj) / (1 - Sj) = (x - Si) / (1 - Sj) := by
    rw [← sub_div]
    congr 1
    ring
  rw [hsub, aux_one_sub Si Sj hSj, div_eq_div_iff (div_ne_zero hSi hSj) hSi,
    div_mul_eq_mul_div, ← mul_div_assoc]

private theorem aux_truncate_lt (y Si Sj : ℝ) (hSi : (1 : ℝ) - Si ≠ 0)
    (hSj : (1 : ℝ) - Sj ≠ 0) :
    ((y - Si) / (1 - Si) - -((Si - Sj) / (1 - Sj)) / (1 - (Si - Sj) / (1 - Sj)))
        / (1 - -((Si - Sj) / (1 - Sj)) / (1 - (Si - Sj) / (1 - Sj)))
      = (y - Sj) / (1 - Sj) := by
  have h1S : 1 - (Si - Sj) / (1 - Sj) ≠ 0 := by
    rw [aux_one_sub Si Sj hSj]
    exact div_ne_zero hSi hSj
  have heq : 1 - -((Si - Sj) / (1 - Sj)) / (1 - (Si - Sj) / (1 - Sj))
      = 1 / (1 - (Si - Sj) / (1 - Sj)) := by
    rw [eq_div_iff h1S, sub_mul, one_mul, div_mul_cancel₀ _ h1S]
    ring
  have hS'mul : -((Si - Sj) / (1 - Sj)) / (1 - (Si - Sj) / (1 - Sj))
      * (1 - (Si - Sj) / (1 - Sj)) = -((Si - Sj) / (1 - Sj)) :=
    div_mul_cancel₀ _ h1S
  have hmul : (y - Si) / (1 - Si) * ((1 - Si) / (1 - Sj)) = (y - Si) / (1 - Sj) := by
    field_simp
  have hdiv1 : ((y - Si) / (1 - Si) - -((Si - Sj) / (1 - Sj)) / (1 - (Si - Sj) / (1 - Sj)))
      / (1 / (1 - (Si - Sj) / (1 - Sj)))
      = ((y - Si) / (1 - Si) - -((Si - Sj) / (1 - Sj)) / (1 - (Si - Sj) / (1 - Sj)))
        * (1 - (Si - Sj) / (1 - Sj)) := by
    rw [one_div, div_inv_eq_mul]
  rw [heq, hdiv1, sub_mul, hS'mul, sub_neg_eq_add, aux_one_sub Si Sj hSj,
    hmul, ← add_div]
  congr 1
  ring

private theorem aux_case_gt (F₀ : ℝ → ℝ) (Di Ai Si Dj Aj Sj : ℝ)
    (hDi : 0 < Di) (hDj : 0 < Dj)
    (hSi1 : Si < 1)
    (hSj1 : Sj < 1)
    (hlt : Si > Sj) :
    shiftDilateTruncate F₀ Di Ai Si
      = shiftDilateTruncate (shiftDilateTruncate F₀ Dj Aj Sj)
          (Di / Dj) (Ai - Di / Dj * Aj) ((Si - Sj) / (1 - Sj)) := by
  have hDi' : Di ≠ 0 := ne_of_gt hDi
  have hDj' : Dj ≠ 0 := ne_of_gt hDj
  have h1Si : (0 : ℝ) < 1 - Si := sub_pos.mpr hSi1
  have h1Sj : (0 : ℝ) < 1 - Sj := sub_pos.mpr hSj1
  have hSpos : 0 < (Si - Sj) / (1 - Sj) := div_pos (sub_pos.mpr hlt) h1Sj
  have hSl1 : (Si - Sj) / (1 - Sj) < 1 := by
    rw [div_lt_one h1Sj]
    linarith
  have h1S : (0 : ℝ) < 1 - (Si - Sj) / (1 - Sj) := sub_pos.mpr hSl1
  funext φ
  simp only [shiftDilateTruncate]
  rw [aux_arg_gt φ Ai Aj Di Dj hDi' hDj']
  by_cases hx : F₀ ((φ - Ai) / Di) ≤ Sj
  · have hinner : (F₀ ((φ - Ai) / Di) - Sj) / (1 - Sj) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (le_of_lt h1Sj)
    rw [max_eq_left hinner]
    have houter : (0 - (Si - Sj) / (1 - Sj)) / (1 - (Si - Sj) / (1 - Sj)) < 0 :=
      div_neg_of_neg_of_pos (sub_neg.mpr hSpos) h1S
    rw [max_eq_left (le_of_lt houter)]
    have hlhs : (F₀ ((φ - Ai) / Di) - Si) / (1 - Si) < 0 :=
      div_neg_of_neg_of_pos (sub_neg.mpr (lt_of_le_of_lt hx hlt)) h1Si
    rw [max_eq_left (le_of_lt hlhs)]
  · have hx' : Sj < F₀ ((φ - Ai) / Di) := not_le.mp hx
    have hinner : 0 ≤ (F₀ ((φ - Ai) / Di) - Sj) / (1 - Sj) :=
      div_nonneg (sub_nonneg.mpr (le_of_lt hx')) (le_of_lt h1Sj)
    rw [max_eq_right hinner]
    rw [aux_truncate_gt _ _ _ (ne_of_gt h1Si) (ne_of_gt h1Sj)]

private theorem aux_case_lt (F₀ : ℝ → ℝ) (Di Ai Si Dj Aj Sj : ℝ)
    (hDi : 0 < Di) (hDj : 0 < Dj)
    (hSi1 : Si < 1)
    (hSj1 : Sj < 1)
    (hlt : Si < Sj) :
    shiftDilateTruncate F₀ Dj Aj Sj
      = shiftDilateTruncate (shiftDilateTruncate F₀ Di Ai Si)
          (1 / (Di / Dj)) (-(Ai - Di / Dj * Aj) / (Di / Dj))
          (-((Si - Sj) / (1 - Sj)) / (1 - (Si - Sj) / (1 - Sj))) := by
  have hDi' : Di ≠ 0 := ne_of_gt hDi
  have hDj' : Dj ≠ 0 := ne_of_gt hDj
  have h1Si : (0 : ℝ) < 1 - Si := sub_pos.mpr hSi1
  have h1Sj : (0 : ℝ) < 1 - Sj := sub_pos.mpr hSj1
  have hSneg : (Si - Sj) / (1 - Sj) < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hlt) h1Sj
  have h1S : (0 : ℝ) < 1 - (Si - Sj) / (1 - Sj) :=
    sub_pos.mpr (lt_trans hSneg zero_lt_one)
  have hS'pos : 0 < -((Si - Sj) / (1 - Sj)) / (1 - (Si - Sj) / (1 - Sj)) :=
    div_pos (neg_pos.mpr hSneg) h1S
  have hS'l1 : -((Si - Sj) / (1 - Sj)) / (1 - (Si - Sj) / (1 - Sj)) < 1 := by
    rw [div_lt_one h1S]
    linarith
  have h1S' : (0 : ℝ) < 1 - -((Si - Sj) / (1 - Sj)) / (1 - (Si - Sj) / (1 - Sj)) :=
    sub_pos.mpr hS'l1
  funext φ
  simp only [shiftDilateTruncate]
  rw [aux_arg_lt φ Ai Aj Di Dj hDi' hDj']
  by_cases hy : F₀ ((φ - Aj) / Dj) ≤ Si
  · have hlhs : (F₀ ((φ - Aj) / Dj) - Sj) / (1 - Sj) < 0 :=
      div_neg_of_neg_of_pos (sub_neg.mpr (lt_of_le_of_lt hy hlt)) h1Sj
    rw [max_eq_left (le_of_lt hlhs)]
    have hinner : (F₀ ((φ - Aj) / Dj) - Si) / (1 - Si) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy) (le_of_lt h1Si)
    rw [max_eq_left hinner]
    have houter : (0 - -((Si - Sj) / (1 - Sj)) / (1 - (Si - Sj) / (1 - Sj)))
        / (1 - -((Si - Sj) / (1 - Sj)) / (1 - (Si - Sj) / (1 - Sj))) < 0 :=
      div_neg_of_neg_of_pos (sub_neg.mpr hS'pos) h1S'
    rw [max_eq_left (le_of_lt houter)]
  · have hy' : Si < F₀ ((φ - Aj) / Dj) := not_le.mp hy
    have hinner : 0 ≤ (F₀ ((φ - Aj) / Dj) - Si) / (1 - Si) :=
      div_nonneg (sub_nonneg.mpr (le_of_lt hy')) (le_of_lt h1Si)
    rw [max_eq_right hinner]
    rw [aux_truncate_lt _ _ _ (ne_of_gt h1Si) (ne_of_gt h1Sj)]

/-- **Relative shift, dilation and truncation of two productivity distributions.**
For a function `F₀ : ℝ → ℝ`, a dilation factor `D`, a shift `A` and a truncated
share `S`, the shift-dilation-truncation transform is
`shiftDilateTruncate F₀ D A S φ = max 0 ((F₀ ((φ - A) / D) - S) / (1 - S))`.
Let `Fi = shiftDilateTruncate F₀ Di Ai Si` and
`Fj = shiftDilateTruncate F₀ Dj Aj Sj` with `Di, Dj > 0` and `Si, Sj ∈ [0, 1)`,
and put `D = Di / Dj`, `A = Ai - D * Aj`, `S = (Si - Sj) / (1 - Sj)`. Then, as
functions on `ℝ`: if `Si > Sj` then `Fi = shiftDilateTruncate Fj D A S`, and if
`Si < Sj` then `Fj = shiftDilateTruncate Fi (1 / D) (-A / D) (-S / (1 - S))`.
So the relative transformation between two such distributions is again a shift, a
dilation and a left truncation, identified without knowing `F₀`.

The statement takes `F₀ : ℝ → ℝ` to be any function, with no monotonicity or limit
hypotheses. It generalises the source's Lemma 1, which states it for a cumulative
distribution function `F₀`; the source does not state it for other functions.

Source: P.-P. Combes, G. Duranton, L. Gobillon, D. Puga and S. Roux, "The productivity
advantages of large cities: distinguishing agglomeration from firm selection",
_Econometrica_ 80(6):2543–2594, 2012, https://doi.org/10.3982/ECTA8442: Section 2, the
distribution (13) of log productivity, and Section 3, Lemma 1 with equations (14)–(15)
(proof in the paper's Appendix C). (Read in the published version.) -/
public theorem relativeShiftDilationTruncation
    (F₀ : ℝ → ℝ) (Di Ai Si Dj Aj Sj : ℝ)
    (hDi : 0 < Di) (hDj : 0 < Dj)
    (hSi0 : 0 ≤ Si) (hSi1 : Si < 1)
    (hSj0 : 0 ≤ Sj) (hSj1 : Sj < 1) :
    let Fi := shiftDilateTruncate F₀ Di Ai Si
    let Fj := shiftDilateTruncate F₀ Dj Aj Sj
    let D := Di / Dj
    let A := Ai - D * Aj
    let S := (Si - Sj) / (1 - Sj)
    (Si > Sj → Fi = shiftDilateTruncate Fj D A S) ∧
    (Si < Sj → Fj = shiftDilateTruncate Fi (1 / D) (-A / D) (-S / (1 - S)))
    := by
  refine ⟨?_, ?_⟩
  · exact fun hlt => aux_case_gt F₀ Di Ai Si Dj Aj Sj hDi hDj hSi1 hSj1 hlt
  · exact fun hlt => aux_case_lt F₀ Di Ai Si Dj Aj Sj hDi hDj hSi1 hSj1 hlt

end WantedExt.Economics.RelativeShiftDilationTruncationWanted

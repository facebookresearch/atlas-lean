/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.ContinuousTuran
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Upper bound for stacked horizontal segments

For fixed `t ≥ 2` and `s, c > 0`, the continuous Turán number of `t` horizontal segments
of length `s` at successive heights `c, 2c, …, tc` is `O(s^(1/t) n^(2 - 1/t))`.

## References

* [J. Geneson, *Continuous Turán Numbers* (Theorem 4.9)][geneson2024continuous]
-/

namespace MetaMathlibExt

open MeasureTheory Set

-- The cylinder over an avoiding set avoids the stacked plus signs: project one arm per level.
private theorem stacked_segments_le {t : ℕ} (ht : 2 ≤ t) {s c n : ℝ}
    (hs : 0 < s) (hc : 0 < c) (hn : 0 < n) :
    opx n {p : ℝ × ℝ | p.1 ∈ Icc 0 s ∧ ∃ i : ℕ, 1 ≤ i ∧ i ≤ t ∧ p.2 = i * c} ≤
      t * c * n + t * (4 * s) ^ (1 / t : ℝ) * n ^ (2 - 1 / t : ℝ) := by
  apply (opx_le_iff (by positivity)).2
  intro S hS hSn hfree
  let T := {v : Fin 3 → ℝ | v 1 ∈ Ioo 0 n ∧ (v 0, v 2) ∈ S}
  have hT : IsOpen T := (isOpen_Ioo.preimage (continuous_apply 1)).inter (hS.preimage (by fun_prop))
  have hTn : T ⊆ Icc 0 (fun _ => n) := by
    intro v hv
    obtain ⟨hx, hz⟩ := hSn hv.2
    have hy := Ioo_subset_Icc_self hv.1
    exact ⟨fun i => by fin_cases i <;> first | exact hx.1 | exact hy.1 | exact hz.1,
      fun i => by fin_cases i <;> first | exact hx.2 | exact hy.2 | exact hz.2⟩
  have hbound : volume.real T ≤ t * c * n ^ 2 + t * (4 * s) ^ (1 / t : ℝ) *
      n ^ (3 - 1 / t : ℝ) := by
    refine (volumeReal_le_opxD hT hTn ?_).trans (opxD_plus_stack_isTheta.opxD_le ht hs hc hn)
    rintro ⟨f, hf, hm⟩
    apply hfree
    let arm (p : ℝ × ℝ) : Fin 3 → ℝ := ![p.1, 0, p.2]
    have harm {p : ℝ × ℝ} (hp : p.1 ∈ Icc 0 s ∧ ∃ i : ℕ, 1 ≤ i ∧ i ≤ t ∧ p.2 = i * c) :
        |arm p 0| ≤ s ∧ |arm p 1| ≤ s ∧ (arm p 0 = 0 ∨ arm p 1 = 0) ∧
          ∃ i : ℕ, 1 ≤ i ∧ i ≤ t ∧ arm p 2 = i * c :=
      ⟨(abs_of_nonneg hp.1.1).trans_le hp.1.2, by simpa [arm] using hs.le, Or.inr rfl, hp.2⟩
    exact ⟨f 0, f 2, fun p hp q hq => hf 0 (arm p) (harm hp) (arm q) (harm hq),
      fun p hp q hq => hf 2 (arm p) (harm hp) (arm q) (harm hq), fun p hp => (hm _ (harm hp)).2⟩
  have he : MeasurePreserving (fun v : Fin 3 → ℝ => (v 1, (v 0, v 2))) volume volume :=
    ((MeasurePreserving.id (volume : Measure ℝ)).prod (volume_preserving_finTwoArrow ℝ)).comp
      (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 1)
  have hvol : volume.real T = n * volume.real S := by
    change (volume ((fun v : Fin 3 → ℝ => (v 1, (v 0, v 2))) ⁻¹' (Ioo 0 n ×ˢ S))).toReal = _
    rw [he.measure_preimage (isOpen_Ioo.prod hS).measurableSet.nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal hn.le]
    rfl
  have hpow : n ^ (3 - 1 / t : ℝ) = n ^ (2 - 1 / t : ℝ) * n := by
    rw [← Real.rpow_add_one hn.ne']; congr 1; ring
  rw [hvol, hpow] at hbound
  apply le_of_mul_le_mul_left _ hn
  linarith only [hbound]

/-- **Upper bound for stacked horizontal segments.** Let $t \ge 2$ be a natural number, let
$s, c > 0$ be real numbers, and let $P_{s,t,c} = [0, s] \times \{c, 2c, \dots, tc\}$ be the union
of the $t$ horizontal segments of length $s$ at heights $c, 2c, \dots, tc$. Then
$\operatorname{opx}(n, P_{s,t,c}) = O(s^{1/t} n^{2 - 1/t})$ as the real number $n$ tends to
infinity, with $s$, $t$ and $c$ fixed.

Since $s$ is fixed, the factor $s^{1/t}$ only changes the implied constant.

Source: Jesse Geneson, *Continuous Turán Numbers*, INTEGERS 24 (2024), Article A1, Theorem 4.9
(`integers-2024-A1-thm-4-9`); `P_{s,t,c}` as defined before Theorem 4.7. -/
public theorem opx_stacked_segments_isBigO {t : ℕ} (ht : 2 ≤ t) {s c : ℝ} (hs : 0 < s)
    (hc : 0 < c) :
    (fun n : ℝ => opx n {p : ℝ × ℝ | p.1 ∈ Set.Icc 0 s ∧
        ∃ i : ℕ, 1 ≤ i ∧ i ≤ t ∧ p.2 = i * c}) =O[Filter.atTop]
      (fun n : ℝ => s ^ (1 / t : ℝ) * n ^ (2 - 1 / t : ℝ)) := by
  let a := 1 / (t : ℝ)
  have ht' : (1 : ℝ) < t := by exact_mod_cast ht
  have ha : 0 < 1 - a := sub_pos.mpr ((div_lt_one (by positivity)).mpr ht')
  have hs' : 0 < s ^ a := Real.rpow_pos_of_pos hs _
  refine Asymptotics.IsBigO.of_bound (1 + t * (4 : ℝ) ^ a) ?_
  filter_upwards [Filter.eventually_gt_atTop 0,
    (tendsto_rpow_atTop ha).eventually_ge_atTop (t * c / s ^ a)] with n hn hlarge
  rw [Real.norm_of_nonneg (opx_nonneg ..), Real.norm_of_nonneg (by positivity)]
  refine (stacked_segments_le ht hs hc hn).trans ?_
  have hlin := mul_le_mul_of_nonneg_right ((div_le_iff₀ hs').mp hlarge) hn.le
  have hpow : n ^ (2 - a) = n ^ (1 - a) * n := by
    rw [← Real.rpow_add_one hn.ne']; congr 1; ring
  change t * c * n + t * (4 * s) ^ a * n ^ (2 - a) ≤ (1 + t * 4 ^ a) * (s ^ a * n ^ (2 - a))
  rw [hpow, Real.mul_rpow (by norm_num) hs.le]
  linarith only [hlin]

end MetaMathlibExt

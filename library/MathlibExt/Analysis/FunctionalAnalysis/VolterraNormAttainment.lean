/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.FunctionalAnalysis.VolterraOperator
import Mathlib.Tactic.Linarith

/-!
# Equality and near equality in the Volterra norm bound

Integration from zero on the real unit interval has operator norm one. Constant inputs attain
the bound, and they are the only ones that do. An input whose primitive nearly preserves its
norm is close in integral mean to one of the two constants of the same norm.
-/

public section

open Set Real intervalIntegral

namespace MathlibExt.Analysis.FunctionalAnalysis.VolterraOperator

local notation "V" => volterraOperator
local notation "rightEnd" => (⟨1, by simp⟩ : Icc (0 : ℝ) 1)

private lemma primitive_of_const {f : VolterraSpace} {c : ℝ} (hc : ∀ x, f x = c)
    (x : Icc (0 : ℝ) 1) : (V f) x = (x : ℝ) * c := by
  rw [volterraOperator_apply]
  calc
    _ = ∫ _ in (0 : ℝ)..(x : ℝ), c := by
      apply integral_congr; rw [uIcc_of_le x.2.1]
      intro t ht
      rw [volterraExtend_apply_of_mem (show t ∈ Icc (0 : ℝ) 1 from ⟨ht.1, ht.2.trans x.2.2⟩)]
      exact hc _
    _ = _ := by simp [integral_const, smul_eq_mul]

private lemma contraction (f : VolterraSpace) : ‖V f‖ ≤ ‖f‖ := by
  simpa using (volterraOperator.le_opNorm f).trans
    (mul_le_mul_of_nonneg_right norm_volterraOperator_le_one (norm_nonneg f))

/-- **The Volterra norm is attained on constants.**
On real continuous functions on $[0,1]$ with the supremum norm, integration from zero has
operator norm one. The constant one has norm one, its primitive is $x\mapsto x$, and that
primitive also has norm one.

Source: proved here from `volterraOperator_apply` and `norm_volterraOperator_le_one`. Compare
Jiří Lebl, *Basic Analysis I*, v6.3, §6.3, Example 6.3.3, p. 250, https://www.jirka.org/ra/,
where integrating the constant one gives the first Picard update after adding the initial value. -/
theorem volterra_norm_attained_on_one :
    ‖V‖ = 1 ∧ ‖(1 : VolterraSpace)‖ = 1 ∧ (∀ x : Icc (0 : ℝ) 1, V 1 x = (x : ℝ)) ∧
      ‖V (1 : VolterraSpace)‖ = 1 := by
  have he (x : Icc (0 : ℝ) 1) : V 1 x = (x : ℝ) := by
    simpa only [mul_one] using primitive_of_const (f := 1) (c := 1) (fun _ ↦ rfl) x
  have hn : ‖V (1 : VolterraSpace)‖ = 1 := by
    apply le_antisymm (by simpa using contraction (1 : VolterraSpace))
    have h := (V (1 : VolterraSpace)).norm_coe_le_norm rightEnd
    simpa only [he, norm_one] using h
  refine ⟨le_antisymm norm_volterraOperator_le_one ?_, norm_one, he, hn⟩
  simpa only [hn, norm_one, mul_one] using volterraOperator.le_opNorm (1 : VolterraSpace)

private lemma endpoint_deficit (f : VolterraSpace) :
    ‖f‖ - |V f rightEnd| ≤ 2 * (‖f‖ - ‖V f‖) := by
  obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (V f).continuous.norm.continuousOn
  have hmax : ‖V f‖ = ‖V f x‖ := le_antisymm
    ((BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun y ↦ hx (mem_univ y))
    ((V f).norm_coe_le_norm x)
  let F := volterraExtend f
  have hF : Continuous F := volterraExtend_continuous f
  have seg (a b : ℝ) (hab : a ≤ b) : ‖∫ t in a..b, F t‖ ≤ ‖f‖ * (b - a) := by
    simpa only [abs_of_nonneg (sub_nonneg.mpr hab)] using
      (norm_integral_le_of_norm_le_const (a := a) (b := b) fun t _ ↦ norm_volterraExtend_le f t)
  have hp : ‖V f x‖ ≤ ‖f‖ * (x : ℝ) := by simpa [volterraOperator_apply, F] using seg 0 x x.2.1
  have hsum : V f x + (∫ t in (x : ℝ)..1, F t) = V f rightEnd :=
    integral_add_adjacent_intervals (hF.intervalIntegrable 0 x) (hF.intervalIntegrable x 1)
  have htail := seg x 1 x.2.2
  have htriangle := norm_sub_le (V f rightEnd) (∫ t in (x : ℝ)..1, F t)
  rw [← eq_sub_of_add_eq hsum] at htriangle
  rw [hmax, ← Real.norm_eq_abs]
  linarith

/-- **A small Volterra norm deficit forces proximity in integral mean to a constant.**
Let $f$ be a real continuous function on $[0,1]$ and $V$ its integration operator from zero.
There is a real constant $c$ with $|c|=\|f\|_\infty$ such that
$\int_0^1 |f(t)-c|\,dt\le 2(\|f\|_\infty-\|Vf\|_\infty)$.

Source: proved here. Related: Jiří Lebl, *Basic Analysis I*, v6.3, §6.3, Example 6.3.3,
p. 250, https://www.jirka.org/ra/, uses integration from zero in the Picard iteration.
The integral-mean estimate is derived here. -/
theorem exists_const_l1_le_twice_volterra_deficit (f : VolterraSpace) :
    ∃ c : ℝ, |c| = ‖f‖ ∧ (∫ t in (0 : ℝ)..1, |volterraExtend f t - c|) ≤ 2 * (‖f‖ - ‖V f‖) := by
  have h := endpoint_deficit f
  have hb (t : ℝ) : |volterraExtend f t| ≤ ‖f‖ := norm_volterraExtend_le f t
  have hf := (volterraExtend_continuous f).intervalIntegrable (μ := MeasureTheory.volume) 0 1
  rcases le_total 0 (V f rightEnd) with hs | hs
  · refine ⟨‖f‖, abs_of_nonneg (norm_nonneg _), ?_⟩
    have e (t : ℝ) : |volterraExtend f t - ‖f‖| = ‖f‖ - volterraExtend f t := by
      rw [abs_of_nonpos (sub_nonpos.mpr (abs_le.mp (hb t)).2), neg_sub]
    simp_rw [e]; rw [integral_sub intervalIntegrable_const hf, integral_const]
    rw [abs_of_nonneg hs] at h
    simpa only [volterraOperator_apply, sub_zero, one_smul] using h
  · refine ⟨-‖f‖, by simp, ?_⟩
    have e (t : ℝ) : |volterraExtend f t - -‖f‖| = volterraExtend f t + ‖f‖ := by
      rw [sub_neg_eq_add, abs_of_nonneg (by linarith [(abs_le.mp (hb t)).1])]
    simp_rw [e]; rw [integral_add hf intervalIntegrable_const, integral_const]
    rw [abs_of_nonpos hs] at h
    simpa only [volterraOperator_apply, sub_zero, one_smul, sub_neg_eq_add, add_comm] using h

/-- **The Volterra operator preserves the supremum norm precisely on constant functions.**
For a real continuous function $f$ on $[0,1]$, the primitive $Vf$ has the same supremum norm
as $f$ if and only if $f$ is constant on the whole interval.

Source: proved here. Compare Jiří Lebl, *Basic Analysis I*, v6.3, §6.3, Example 6.3.3,
p. 250, https://www.jirka.org/ra/, on integration from zero. The classification of all
equality cases is a separate result. -/
theorem norm_volterra_apply_eq_iff_const (f : VolterraSpace) :
    ‖V f‖ = ‖f‖ ↔ ∃ c : ℝ, ∀ x : Icc (0 : ℝ) 1, f x = c := by
  constructor
  · intro he
    obtain ⟨c, _, h⟩ := exists_const_l1_le_twice_volterra_deficit f
    rw [he, sub_self, mul_zero] at h
    refine ⟨c, fun x ↦ ?_⟩; by_contra hne
    have hp : 0 < ∫ t in (0 : ℝ)..1, |volterraExtend f t - c| :=
      integral_pos zero_lt_one ((volterraExtend_continuous f).sub continuous_const).abs.continuousOn
        (fun _ _ ↦ abs_nonneg _) ⟨x, x.2, by
          rw [volterraExtend_apply_of_mem x.2]; exact abs_pos.mpr (sub_ne_zero.mpr hne)⟩
    exact h.not_gt hp
  · rintro ⟨c, hc⟩
    refine le_antisymm (contraction f) ?_
    have h₁ : ‖f‖ ≤ ‖c‖ := (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr
      (fun x ↦ by rw [hc])
    have h₂ := (V f).norm_coe_le_norm rightEnd
    rw [primitive_of_const hc, show (rightEnd : ℝ) = 1 by rfl, one_mul] at h₂
    exact h₁.trans h₂

end MathlibExt.Analysis.FunctionalAnalysis.VolterraOperator

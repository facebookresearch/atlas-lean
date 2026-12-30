/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.RobinCriterion.TailIntegral
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Uniqueness from real tail integrals

Suppose `f` is continuous on `[1,∞)` and its integrals against `x^(-s)` on this
half-line converge absolutely and vanish for every real `s > 1`. Taking `s = 2+n`
gives zero polynomial moments in `1/x` with weight `x^(-2)`. A continuous test
function on `[0,1]` and continuity of `f` then give `f = 0` on `[1,∞)`.
-/

namespace MetaMathlibExt.Robin

variable {f : ℝ → ℝ}

private theorem polynomial_moments (h : ∀ s : ℝ, 1 < s → HasTailIntegral f s 0)
    (p : Polynomial ℝ) :
    HasTailIntegral (fun x => p.eval x⁻¹ * f x) 2 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    exact (hp.add hq).congr (by intro x _; simp [add_mul]) (by simp)
  | monomial n a =>
    have he : Set.EqOn (fun x : ℝ => (a * f x) * x ^ (-(2 + (n : ℝ))))
        (fun x => (Polynomial.eval x⁻¹ (Polynomial.monomial n a) * f x) * x ^ (-(2 : ℝ)))
        (Set.Ioi 1) := by
      intro x hx
      have hx' : 0 < x := zero_lt_one.trans hx
      dsimp only
      rw [Polynomial.eval_monomial, neg_add, Real.rpow_add hx', Real.rpow_neg hx'.le (n : ℝ),
        Real.rpow_natCast, inv_pow]
      ring
    have hi := (h (2 + n) (by linarith [Nat.cast_nonneg (α := ℝ) n])).scale a
    exact ⟨(MeasureTheory.integrableOn_congr_fun he measurableSet_Ioi).mp hi.1,
      (MeasureTheory.setIntegral_congr_fun measurableSet_Ioi he).symm.trans
        (hi.2.trans (mul_zero a))⟩

private theorem test_moment (h : ∀ s : ℝ, 1 < s → HasTailIntegral f s 0)
    (g : ℝ → ℝ) (hg : Continuous g) (hb : ∀ y, ‖g y‖ ≤ |y|) :
    HasTailIntegral (fun x => g x⁻¹ * f x) 2 0 := by
  let w := fun x => f x * x ^ (-(2 : ℝ))
  let μ := MeasureTheory.volume.restrict (Set.Ioi (1 : ℝ))
  have hw : MeasureTheory.Integrable w μ := (h 2 (by norm_num)).1
  have ht : MeasureTheory.Integrable (fun x => g x⁻¹ * w x) μ := by
    refine hw.mono ((hg.measurable.comp measurable_inv).aestronglyMeasurable.mul hw.1) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
    have hx' : 0 < x := zero_lt_one.trans hx
    rw [norm_mul]
    apply mul_le_of_le_one_left (norm_nonneg _)
    exact (hb x⁻¹).trans (by rw [abs_of_pos (by positivity)]; exact inv_le_one_of_one_le₀ hx.le)
  simp only [HasTailIntegral, mul_assoc]
  refine ⟨ht, ?_⟩
  apply norm_le_zero_iff.mp
  have hl := (tendsto_nhdsWithin_of_tendsto_nhds
    (s := Set.Ioi (0 : ℝ)) (Filter.tendsto_id (α := ℝ) (x := nhds 0))).mul_const
      (∫ x, ‖w x‖ ∂μ)
  rw [zero_mul] at hl
  refine ge_of_tendsto hl ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 g hg.continuousOn ε hε
  have hq := polynomial_moments h p
  simp only [HasTailIntegral, mul_assoc] at hq
  change ‖∫ x, g x⁻¹ * w x ∂μ‖ ≤ ε * ∫ x, ‖w x‖ ∂μ
  rw [← sub_zero (∫ x, g x⁻¹ * w x ∂μ), ← hq.2, ← MeasureTheory.integral_sub ht hq.1,
    ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.norm_integral_le_of_norm_le (hw.norm.const_mul _) ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
  have hx' : 0 < x := zero_lt_one.trans hx
  change ‖g x⁻¹ * w x - p.eval x⁻¹ * w x‖ ≤ _
  rw [← sub_mul, norm_mul, Real.norm_eq_abs, abs_sub_comm]
  exact mul_le_mul_of_nonneg_right
    (hp _ ⟨by positivity, inv_le_one_of_one_le₀ hx.le⟩).le (norm_nonneg _)

private theorem zero_of_moments (hf : ContinuousOn f (Set.Ici 1))
    (h : ∀ s : ℝ, 1 < s → HasTailIntegral f s 0) :
    Set.EqOn f 0 (Set.Ici 1) := by
  let u := fun y : ℝ => f (max 1 y⁻¹)
  let g := fun y : ℝ => y * (u y / (1 + |u y|))
  have hb (y : ℝ) : ‖g y‖ ≤ |y| := by
    rw [Real.norm_eq_abs, show g y = _ from rfl, abs_mul, abs_div,
      abs_of_pos (show 0 < 1 + |u y| by positivity)]
    exact mul_le_of_le_one_right (abs_nonneg _)
      ((div_le_one (by positivity)).mpr (by linarith))
  have hg : Continuous g := by
    apply continuous_iff_continuousAt.mpr
    intro y
    by_cases hy : y = 0
    · subst y
      change Filter.Tendsto g (nhds 0) (nhds (g 0))
      rw [show g 0 = 0 by simp [g]]
      exact squeeze_zero_norm hb (by
        simpa using (continuous_abs.tendsto (0 : ℝ)))
    · have hu : ContinuousAt u y :=
        (hf _ (show max 1 y⁻¹ ∈ Set.Ici (1 : ℝ) from le_max_left _ _)).tendsto.comp
          (tendsto_nhdsWithin_iff.mpr ⟨(continuousAt_const (y := (1 : ℝ))).max
            (continuousAt_id.inv₀ hy), Filter.Eventually.of_forall fun _ => le_max_left _ _⟩)
      exact continuousAt_id.mul (hu.div (continuousAt_const.add hu.abs) (by positivity))
  have ht := test_moment h g hg hb
  let v := fun x => g x⁻¹ * f x * x ^ (-(2 : ℝ))
  have he (x : ℝ) (hx : 1 ≤ x) :
      v x = x⁻¹ * (f x ^ 2 / (1 + |f x|)) * x ^ (-(2 : ℝ)) := by
    simp only [v, g, u, inv_inv, max_eq_right hx]
    ring
  have hc : ContinuousOn v (Set.Ioi 1) := by
    have hn : ∀ x ∈ Set.Ioi (1 : ℝ), x ≠ 0 := fun _ hx => (zero_lt_one.trans hx).ne'
    exact ((hg.comp_continuousOn (continuousOn_id.inv₀ hn)).mul
      (hf.mono Set.Ioi_subset_Ici_self)).mul (continuousOn_id.rpow_const (fun x hx => Or.inl
        (hn x hx)))
  have hv : v =ᵐ[MeasureTheory.volume.restrict (Set.Ioi 1)] 0 := by
    refine (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae ?_ ht.1).mp ht.2
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
    change 0 ≤ v x
    have hx' : 0 < x := zero_lt_one.trans hx
    rw [he x hx.le]
    positivity
  have hz := MeasureTheory.Measure.eqOn_of_ae_eq hv hc continuousOn_const
    (by rw [isOpen_Ioi.interior_eq]; exact subset_closure)
  refine Set.EqOn.of_subset_closure (s := Set.Ioi 1) ?_ hf continuousOn_const
    Set.Ioi_subset_Ici_self (by rw [closure_Ioi])
  intro x hx
  have hx' : 0 < x := zero_lt_one.trans hx
  have hz' : v x = 0 := hz hx
  rw [he x hx.le] at hz'
  change f x = 0
  by_contra hn
  exact (ne_of_gt (by positivity)) hz'

/-- Two continuous functions on `[1,∞)` with the same absolutely convergent
weighted integrals at all real exponents `s > 1` agree on that half-line. -/
public theorem eqOn_of_tail_integrals {g : ℝ → ℝ} {a : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ici 1)) (hg : ContinuousOn g (Set.Ici 1))
    (h : ∀ s, 1 < s → HasTailIntegral f s (a s))
    (h' : ∀ s, 1 < s → HasTailIntegral g s (a s)) : Set.EqOn f g (Set.Ici 1) := by
  intro x hx
  exact sub_eq_zero.mp (zero_of_moments (f := fun x => f x - g x) (hf.sub hg)
    (fun s hs => by simpa using (h s hs).sub (h' s hs)) hx)

end MetaMathlibExt.Robin

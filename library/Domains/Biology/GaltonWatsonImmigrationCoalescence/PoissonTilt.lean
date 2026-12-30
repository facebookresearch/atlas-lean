/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.GaltonWatsonImmigrationCoalescence.PoissonFunctional
import Mathlib.Analysis.Calculus.DSlope

/-!
# A tilted first moment of Poisson family measures

For a Poisson family measure supported on `(0, ∞)` with σ-finite intensity `ν`, let `f` and `g`
be nonnegative measurable functions integrable against that intensity. The first moment marked
by `g` and tilted by `f` equals the Laplace functional at `f` times `∫ exp (-f) g dν`.
-/

namespace WantedExt.Biology.GaltonWatsonImmigrationCoalescenceWanted

open MeasureTheory ProbabilityTheory Filter Topology Real Set

private abbrev scale (n : ℕ) : ℝ := n + 1
private noncomputable def diffExp (n : ℕ) (y : ℝ) := scale n * (1 - exp (-y / scale n))

private theorem diff_bounds (n : ℕ) {y : ℝ} (hy : 0 ≤ y) : 0 ≤ diffExp n y ∧ diffExp n y ≤ y := by
  have hc : 0 < scale n := by dsimp [scale]; positivity
  unfold diffExp
  constructor
  · apply mul_nonneg hc.le
    exact sub_nonneg.mpr (exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hy) hc.le))
  · rw [← le_div_iff₀' hc]
    rw [neg_div]
    linarith [add_one_le_exp (-(y / scale n))]

private theorem diff_lim {y : ℕ → ℝ} {a : ℝ} (hy : Tendsto y atTop (𝓝 a)) :
    Tendsto (fun n => diffExp n (y n)) atTop (𝓝 a) := by
  have hsc : Tendsto scale atTop atTop := tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hz := hy.neg.div_atTop hsc
  have hd := Real.hasDerivAt_exp 0
  have hs := (continuousAt_dslope_same.2 hd.differentiableAt).tendsto.comp hz
  rw [dslope_same, hd.deriv, exp_zero] at hs
  rw [← mul_one a]
  apply (hy.mul hs).congr
  intro n
  let z := -y n / scale n
  have h := sub_smul_dslope exp 0 z
  simp only [sub_zero, smul_eq_mul, exp_zero] at h
  change y n * dslope exp 0 z = scale n * (1 - exp z)
  rw [show exp z = z * dslope exp 0 z + 1 by linarith]
  have hscn : scale n ≠ 0 := by dsimp [scale]; positivity
  dsimp [z]
  field_simp [hscn]
  ring

private theorem tilted_diff_lim {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {A B : Ω → ℝ}
    (hA : AEMeasurable A P) (hB : Integrable B P) (ha : ∀ x, 0 ≤ A x) (hb : ∀ x, 0 ≤ B x) :
    Tendsto (fun n => ∫ x, exp (-A x) * diffExp n (B x) ∂P) atTop
      (𝓝 (∫ x, exp (-A x) * B x ∂P)) := by
  apply tendsto_integral_of_dominated_convergence B
  · intro n
    have hm : Measurable (diffExp n) := by unfold diffExp; fun_prop
    exact (hA.neg.exp.mul (hm.comp_aemeasurable hB.aemeasurable)).aestronglyMeasurable
  · exact hB
  · intro n
    refine ae_of_all _ fun x => ?_
    obtain ⟨hd, hle⟩ := diff_bounds n (hb x)
    rw [Real.norm_of_nonneg (mul_nonneg (exp_pos _).le hd)]
    exact (mul_le_of_le_one_left hd (exp_le_one_iff.mpr (neg_nonpos.mpr (ha x)))).trans hle
  · exact ae_of_all _ fun x => (diff_lim (tendsto_const_nhds (x := B x))).const_mul _

private theorem exp_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {A : Ω → ℝ} (hA : AEMeasurable A P) (ha : ∀ x, 0 ≤ A x) : Integrable (fun x => exp (-A x)) P :=
  Integrable.of_bound hA.neg.exp.aestronglyMeasurable 1 (ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (exp_pos _).le]; exact exp_le_one_iff.mpr (neg_nonpos.mpr (ha x)))

private theorem oneSubExp_int {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A : Ω → ℝ} (hA : Integrable A P) (ha : ∀ x, 0 ≤ A x) :
    Integrable (fun x => 1 - exp (-A x)) P := by
  refine hA.mono' (by exact (aemeasurable_const.sub hA.aemeasurable.neg.exp).aestronglyMeasurable)
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (ha x))))]
  linarith [add_one_le_exp (-A x)]

private theorem damp_add (a b : ℝ) (n : ℕ) :
    1 - exp (-(a + b / scale n)) = (1 - exp (-a)) + exp (-a) * diffExp n b / scale n := by
  have hn : scale n ≠ 0 := by dsimp [scale]; positivity
  rw [neg_add_rev, exp_add, ← neg_div]
  unfold diffExp
  field_simp
  ring

private theorem diff_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {a b : Ω → ℝ} (ham : Measurable a) (hbm : Measurable b) (hi : Integrable b P)
    (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x) (n : ℕ) :
    Integrable (fun x => exp (-a x) * diffExp n (b x)) P := by
  apply hi.mono' (by unfold diffExp; fun_prop)
  refine ae_of_all _ fun x => ?_
  have hh := diff_bounds n (hb x)
  rw [Real.norm_of_nonneg (mul_nonneg (exp_pos _).le hh.1)]
  exact (mul_le_of_le_one_left hh.1 (exp_le_one_iff.mpr (neg_nonpos.mpr (ha x)))).trans hh.2

/-- A marked first moment under exponential tilting. Both test functions may be unbounded;
only their first intensity integrals are required to be finite. -/
public theorem familyPoisson_tilted {Θ : Type*} [MeasurableSpace Θ] {Q : Measure Θ}
    [IsProbabilityMeasure Q] {W : Θ → Measure ℝ} {ν : Measure ℝ} (h : PoissonCountsOn Q W ν (Ioi 0))
    {f g : ℝ → ℝ} (hfm : Measurable f) (hgm : Measurable g) (hfn : ∀ r, 0 ≤ f r)
    (hgn : ∀ r, 0 ≤ g r) (hfi : Integrable f (ν.restrict (Ioi 0)))
    (hgi : Integrable g (ν.restrict (Ioi 0))) :
    (∫ x, exp (-(∫ y, f y ∂W x)) * (∫ y, g y ∂W x) ∂Q) =
      exp (-(∫ y, (1 - exp (-f y)) ∂ν.restrict (Ioi 0))) *
        (∫ y, exp (-f y) * g y ∂ν.restrict (Ioi 0)) := by
  let μ := ν.restrict (Ioi 0)
  let A (x : Θ) := ∫ r, f r ∂W x
  let B (x : Θ) := ∫ r, g r ∂W x
  let J := ∫ y, (1 - exp (-f y)) ∂μ
  let K (n : ℕ) := ∫ y, exp (-f y) * diffExp n (g y) ∂μ
  have hF := familyPoisson_test_integrable h hfm hfn hfi
  have hG := familyPoisson_test_integrable h hgm hgn hgi
  have ha (x : Θ) : 0 ≤ A x := integral_nonneg hfn
  have hb (x : Θ) : 0 ≤ B x := integral_nonneg hgn
  have hL := tilted_diff_lim Q hF.2.aemeasurable hG.2 ha hb
  have hR := ((diff_lim (tilted_diff_lim μ hfm.aemeasurable hgi hfn hgn))).const_mul (exp (-J))
  apply tendsto_nhds_unique hL
  apply hR.congr
  intro n
  let d := scale n
  have hd : 0 < d := by dsimp [d, scale]; positivity
  let fg (y : ℝ) := f y + g y / d
  have hfgm : Measurable fg := hfm.add (hgm.div_const d)
  have hfgn (y : ℝ) : 0 ≤ fg y := add_nonneg (hfn y) (div_nonneg (hgn y) hd.le)
  have hlaw := familyPoisson_laplace h hfgm hfgn (hfi.add (hgi.div_const d))
  have heq : (fun x => ∫ r, fg r ∂W x) =ᵐ[Q] (fun x => A x + B x / d) := by
    filter_upwards [hF.1, hG.1] with x hx hy
    change (∫ r, f r + g r / d ∂W x) = _
    rw [integral_add hx (hy.div_const d), integral_div]
  have hJ : (∫ y, (1 - exp (-fg y)) ∂μ) = J + K n / d := by
    simp_rw [fg, show ∀ r, (1 - exp (-(f r + g r / d))) = _ from fun r => damp_add (f r) (g r) n]
    rw [integral_add (oneSubExp_int hfi hfn) ((diff_integrable hfm hgm hgi hfn hgn n).div_const d),
      integral_div]
  have hshift : (∫ x, exp (-(A x + B x / d)) ∂Q) = exp (-(J + K n / d)) := by
    rw [← hJ, ← hlaw]
    apply integral_congr_ae
    filter_upwards [heq] with x hx
    rw [hx]
  have h0 : (∫ x, exp (-A x) ∂Q) = exp (-J) := familyPoisson_laplace h hfm hfn hfi
  have hsub : Integrable (fun x => exp (-(A x + B x / d))) Q :=
    exp_integrable (hF.2.aemeasurable.add (hG.2.aemeasurable.div_const d))
      (fun x => add_nonneg (ha x) (div_nonneg (hb x) hd.le))
  have iden (a b : ℝ) : exp (-a) * diffExp n b = d * (exp (-a) - exp (-(a + b / d))) := by
    rw [neg_add_rev, exp_add, ← neg_div]
    dsimp [diffExp, d]
    ring
  change exp (-J) * diffExp n (K n) = ∫ x, exp (-A x) * diffExp n (B x) ∂Q
  simp_rw [iden]
  rw [integral_const_mul, integral_sub (exp_integrable hF.2.aemeasurable ha) hsub, h0, hshift]

end WantedExt.Biology.GaltonWatsonImmigrationCoalescenceWanted

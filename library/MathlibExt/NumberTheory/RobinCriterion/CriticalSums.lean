/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.RobinCriterion.XiDisc
import MathlibExt.NumberTheory.Harmonic.EulerMascheroniDecimal
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The mass of the critical zeros under the Riemann hypothesis

At positive centered arguments the paired contributions are nonnegative. Bounding each
finite subsum by the limit of the disk sums first gives summability. Dominated convergence
then gives the exact sum, in particular at the point corresponding to `s = 1`.
-/

namespace MetaMathlibExt.Robin

/-- The paired rational kernel at real `x` for the critical ordinate `t`,
including the multiplicity of the zero. -/
@[expose] public noncomputable def xiKernel (x : ℝ) (t : Ordinate) : ℝ :=
  multiplicity t * (2 * x / (x ^ 2 + t.val ^ 2))

/-- Weight of the positive critical ordinate `t` at the centered argument one half. -/
@[expose] public noncomputable def xiMass (t : Ordinate) : ℝ :=
  multiplicity t / (1 / 4 + t.val ^ 2)

private theorem diskTerm_bounds {x R : ℝ} (hx : 0 < x) (t : Ordinate) (hr : t.val < R) :
    0 ≤ diskTerm R x t ∧ diskTerm R x t ≤ xiKernel x t := by
  have ht := t.property.1
  unfold diskTerm xiKernel
  constructor
  · apply mul_nonneg (Nat.cast_nonneg _)
    rw [sub_nonneg, div_le_div_iff₀ (by positivity) (by positivity)]
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le hr.le 4)
      (show 0 ≤ 2 * x by positivity)
    linarith
  · exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (Nat.cast_nonneg _)

private theorem diskTerm_limit {R : ℕ → ℝ} (hr : Filter.Tendsto R Filter.atTop Filter.atTop)
    (x : ℝ) (t : Ordinate) :
    Filter.Tendsto (fun n => diskTerm (R n) x t) Filter.atTop (nhds (xiKernel x t)) := by
  have h : Filter.Tendsto (fun n => R n ^ 4 + t.val ^ 2 * x ^ 2) Filter.atTop Filter.atTop :=
    ((Filter.tendsto_pow_atTop (by decide : 4 ≠ 0)).comp hr).atTop_add tendsto_const_nhds
  have h' := h.const_div_atTop (2 * x * t.val ^ 2)
  simpa [diskTerm, xiKernel] using
    (h'.const_sub (2 * x / (x ^ 2 + t.val ^ 2))).const_mul (multiplicity t : ℝ)

private theorem kernel_sum (rh : RiemannHypothesis) {x : ℝ} (hx : 0 < x) :
    HasSum (xiKernel x) (logDeriv centeredXi x).re := by
  classical
  obtain ⟨R, S, hR, hs, h⟩ := exists_disk_sums rh
  let g := fun n (t : Ordinate) => if t ∈ S n then diskTerm (R n) x t else 0
  have hg (t : Ordinate) : Filter.Tendsto (fun n => g n t) Filter.atTop (nhds (xiKernel x t)) := by
    apply (diskTerm_limit hR x t).congr'
    filter_upwards [hR.eventually (Filter.eventually_gt_atTop t.val)] with n hn
    simp [g, (hs n t).mpr hn]
  have hpos (t : Ordinate) : 0 ≤ xiKernel x t := by unfold xiKernel; positivity
  have hb (n : ℕ) (t : Ordinate) : 0 ≤ g n t ∧ g n t ≤ xiKernel x t := by
    by_cases ht : t ∈ S n
    · simpa [g, ht] using diskTerm_bounds hx t ((hs n t).mp ht)
    · simp [g, ht, hpos t]
  have hlim : Filter.Tendsto (fun n => ∑ t ∈ S n, g n t) Filter.atTop
      (nhds (logDeriv centeredXi x).re) := by
    apply (h x hx).congr
    exact fun n => Finset.sum_congr rfl (fun t ht => by simp [g, ht])
  have hsum : Summable (xiKernel x) := by
    refine summable_of_sum_le (c := (logDeriv centeredXi x).re) hpos fun u => ?_
    have hsub : ∀ᶠ n in Filter.atTop, u ⊆ S n :=
      (Filter.eventually_all_finset u).mpr fun t _ => by
        filter_upwards [hR.eventually (Filter.eventually_gt_atTop t.val)] with n hn
        exact (hs n t).mpr hn
    refine le_of_tendsto_of_tendsto (tendsto_finsetSum u (fun t _ => hg t)) hlim ?_
    filter_upwards [hsub] with n hn
    exact Finset.sum_le_sum_of_subset_of_nonneg hn (fun t _ _ => (hb n t).1)
  have hts := tendsto_tsum_of_dominated_convergence (f := g) hsum hg
    (Filter.Eventually.of_forall fun n t => by
      rw [Real.norm_of_nonneg (hb n t).1]
      exact (hb n t).2)
  have hts' := hts.congr (f₂ := fun n => ∑ t ∈ S n, g n t) fun n =>
    tsum_eq_sum (s := S n) (fun t ht => by simp [g, ht])
  exact (tendsto_nhds_unique hts' hlim) ▸ hsum.hasSum

/-- Under the Riemann hypothesis, for every real `x > 0`, the multiplicity-weighted
paired kernels sum to the real part of `ξ′/ξ` at `1/2 + x`. -/
public theorem xiKernel_hasSum (rh : RiemannHypothesis) {x : ℝ} (hx : 0 < x) :
    HasSum (xiKernel x) (logDeriv RiemannXi.riemannXi (1 / 2 + (x : ℂ))).re := by
  have h := kernel_sum rh hx
  have he := logDeriv_comp (f := RiemannXi.riemannXi) (g := fun z : ℂ => 1 / 2 + z)
    (x := (x : ℂ)) (RiemannXi.differentiable_riemannXi _) (by fun_prop)
  rw [((hasDerivAt_id' _).const_add (1 / 2 : ℂ)).deriv, mul_one] at he
  change logDeriv centeredXi x = _ at he
  rwa [he] at h

/-- The logarithmic derivative of xi at one, evaluated via the entire part of the
completed zeta function. -/
public theorem logDeriv_xi_one :
    logDeriv RiemannXi.riemannXi 1 =
      (((Real.eulerMascheroniConstant - Real.log (4 * Real.pi)) / 2 + 1 : ℝ) : ℂ) := by
  have hid := hasDerivAt_id' (1 : ℂ)
  have hd : HasDerivAt RiemannXi.riemannXi (1 / 2 * completedRiemannZeta₀ 1) 1 := by
    unfold RiemannXi.riemannXi
    simpa using ((((hid.mul (hid.sub_const 1)).div_const 2).mul
      (differentiable_completedZeta₀ 1).hasDerivAt).add_const (1 / 2))
  rw [logDeriv_apply, hd.deriv, completedRiemannZeta₀_one, RiemannXi.riemannXi]
  rw [Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_sub,
    Complex.ofReal_log (by positivity)]
  push_cast
  ring

/-- Under the Riemann hypothesis, the sum over positive critical ordinates of their
multiplicities divided by `1/4 + t^2` equals `1 + (γ - log (4π)) / 2`. -/
public theorem xiMass_hasSum (rh : RiemannHypothesis) :
    HasSum xiMass ((Real.eulerMascheroniConstant - Real.log (4 * Real.pi)) / 2 + 1) := by
  have h := xiKernel_hasSum rh (x := 1 / 2) (by norm_num)
  have he : xiKernel (1 / 2) = xiMass := by
    funext t
    unfold xiKernel xiMass
    norm_num
    ring
  rw [he, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
    show (1 / 2 + 1 / 2 : ℂ) = 1 by ring, logDeriv_xi_one, Complex.ofReal_re] at h
  exact h

/-- Under the Riemann hypothesis the sum of the weights at positive critical ordinates
is strictly below `1/40`. -/
public theorem xiMass_lt (rh : RiemannHypothesis) : ∑' t, xiMass t < 1 / 40 := by
  have h := Real.log_le_sub_one_of_pos (show 0 < 3 / Real.pi by positivity)
  rw [Real.log_div (by norm_num) Real.pi_pos.ne'] at h
  have hp : 3 / Real.pi < 0.956 := by
    rw [div_lt_iff₀ Real.pi_pos]
    linarith [Real.pi_gt_d4]
  rw [(xiMass_hasSum rh).tsum_eq, Real.log_mul (by norm_num) Real.pi_pos.ne',
    show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  linarith [Real.eulerMascheroniConstant_mem_Ioo_decimal.2, Real.log_two_gt_d9,
    Real.log_three_gt_d9]

end MetaMathlibExt.Robin

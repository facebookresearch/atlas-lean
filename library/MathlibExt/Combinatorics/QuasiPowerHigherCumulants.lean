/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Moments.ComplexMGF
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Higher cumulants under a quasi-power approximation

`MathlibExt.Combinatorics.QuasiPowerHigherCumulantsWanted.higher_cumulants_of_quasi_power`
bounds the error in each fixed higher cumulant using Cauchy's estimate for the logarithm of the
ratio of the moment generating function to its quasi-power approximation.

Source: Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge
University Press, 2009, §IX.5, Lemma IX.1, (31); Note IX.21.
-/

@[expose] public section

open Filter ProbabilityTheory Set
open scoped Topology

namespace MathlibExt.Combinatorics.QuasiPowerHigherCumulantsWanted

private lemma iteratedDeriv_log_of_eventually_exp {F M : ℂ → ℂ} (hF : AnalyticAt ℂ F 0)
    (hM₀ : M 0 = 1) (hExp : (fun z ↦ Complex.exp (F z)) =ᶠ[𝓝 0] M)
    {j : ℕ} (hj : 0 < j) :
    iteratedDeriv j (fun z ↦ Complex.log (M z)) 0 = iteratedDeriv j F 0 := by
  -- Subtracting the value at zero puts the exponent in the principal strip nearby.
  have hExp₀ : Complex.exp (F 0) = 1 := hExp.eq_of_nhds.trans hM₀
  have hIm : ContinuousAt (fun z ↦ (F z - F 0).im) 0 :=
    Complex.continuous_im.continuousAt.comp (hF.continuousAt.sub continuousAt_const)
  have hNear : ∀ᶠ z in 𝓝 (0 : ℂ), (F z - F 0).im ∈ Set.Ioo (-Real.pi) Real.pi :=
    hIm.eventually (Ioo_mem_nhds (by simp [Real.pi_pos]) (by simp [Real.pi_pos]))
  have hLog : (fun z ↦ Complex.log (M z)) =ᶠ[𝓝 0] fun z ↦ F z - F 0 := by
    filter_upwards [hExp, hNear] with z hz hImz
    rw [← Complex.log_exp hImz.1 hImz.2.le, Complex.exp_sub, hExp₀, div_one, hz]
  rw [hLog.iteratedDeriv_eq j, iteratedDeriv_fun_sub hF.contDiffAt contDiffAt_const]
  simp [iteratedDeriv_const, hj.ne']

-- Keep the frozen binders hXmeas, hbpos, and hbtop. The estimate only needs hXint for
-- analyticity of the MGF, and it uses each b n as a fixed scalar.
set_option linter.unusedVariables false in
/--
**Higher cumulants under a quasi-power approximation.** Let $X_n$ be real random variables on a
probability space whose moment generating functions $M_n(t) = \mathbb{E}[\exp(tX_n)]$ are finite
for $-R < t < R$ with $R > 0$, and write $M_n(s)$ for their holomorphic extensions to the disc
$|s| < R$. Let $U, V$ be holomorphic on a neighbourhood of $|s| \le R$, and let $b_n, h_n$ be
positive reals tending to infinity. Suppose $M_n(s) = \exp(b_n U(s) + V(s))(1 + O(h_n^{-1}))$
uniformly for $|s| < R$. For fixed $j \ge 3$, the $j$th cumulant
$c_{n,j}$, the $j$th derivative at zero of $s \mapsto \mathrm{Log}\, M_n(s)$ with the principal
logarithm, satisfies $c_{n,j} = b_n U^{(j)}(0) + V^{(j)}(0) + O_j(h_n^{-1})$ as $n \to \infty$,
with the $O_j$ constant allowed to depend on $j$.

Source: Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge
University Press, 2009, §IX.5, Lemma IX.1, (31) and the fixed-order differentiation of the
logarithm in the first paragraph of its proof, p. 646; Note IX.21, p. 647
(https://ac.cs.princeton.edu/home/AC.pdf). For the transform and cumulant-generating function
conventions, see §IX.4.2, p. 639, and Appendix C.3, Note C.4, p. 774.
-/
public theorem higher_cumulants_of_quasi_power
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ]
    (R : ℝ) (hR : 0 < R)
    (X : ℕ → Ω → ℝ)
    (hXmeas : ∀ n, Measurable (X n))
    (hXint : ∀ n, ∀ t ∈ Set.Ioo (-R) R,
      MeasureTheory.Integrable (fun ω => Real.exp (t * X n ω)) μ)
    (U V : ℂ → ℂ)
    (hUV : ∃ R' : ℝ, R < R' ∧
      DifferentiableOn ℂ U (Metric.ball (0 : ℂ) R') ∧
      DifferentiableOn ℂ V (Metric.ball (0 : ℂ) R'))
    (b h : ℕ → ℝ)
    (hbpos : ∀ n, 0 < b n) (hhpos : ∀ n, 0 < h n)
    (hbtop : Filter.Tendsto b Filter.atTop Filter.atTop)
    (hhtop : Filter.Tendsto h Filter.atTop Filter.atTop)
    (hquasi : ∃ C : ℝ, Filter.Eventually
      (fun n => ∀ s ∈ Metric.ball (0 : ℂ) R,
        ‖ProbabilityTheory.complexMGF (X n) μ s /
          Complex.exp (((b n : ℂ) * U s + V s)) - 1‖ ≤ C * (h n)⁻¹)
      Filter.atTop)
    (j : ℕ) (hj : 3 ≤ j) :
    Asymptotics.IsBigO Filter.atTop
      (fun n => iteratedDeriv j
        (fun s => Complex.log (ProbabilityTheory.complexMGF (X n) μ s)) (0 : ℂ) -
        ((b n : ℂ) * iteratedDeriv j U (0 : ℂ) + iteratedDeriv j V (0 : ℂ)))
      (fun n => (h n)⁻¹) := by
  obtain ⟨R', hRR', hU, hV⟩ := hUV
  obtain ⟨C, hC⟩ := hquasi
  have hInv : Tendsto (fun n ↦ C * (h n)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp hhtop).const_mul C
  let r : ℝ := R / 2
  have hr : 0 < r := half_pos hR
  have hrR : r < R := half_lt_self hR
  have h₀ : (0 : ℂ) ∈ Metric.ball 0 R := Metric.mem_ball_self hR
  have hUa := (hU.mono (Metric.ball_subset_ball hRR'.le)).analyticOnNhd Metric.isOpen_ball
  have hVa := (hV.mono (Metric.ball_subset_ball hRR'.le)).analyticOnNhd Metric.isOpen_ball
  refine Asymptotics.IsBigO.of_bound
    ((j.factorial : ℝ) * ((3 / 2 : ℝ) * C) / r ^ j) ?_
  filter_upwards [hC, hInv.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
    with n hn hSmall
  let M := complexMGF (X n) μ
  let A : ℂ → ℂ := fun z ↦ (b n : ℂ) * U z + V z
  let Q : ℂ → ℂ := fun z ↦ M z / Complex.exp (A z)
  let L : ℂ → ℂ := fun z ↦ Complex.log (Q z)
  have hStrip : Set.Ioo (-R) R ⊆ interior (integrableExpSet (X n) μ) := by
    rw [← interior_Ioo (a := -R) (b := R)]
    exact interior_mono (hXint n)
  have hMa : AnalyticOnNhd ℂ M (Metric.ball 0 R) := by
    refine analyticOnNhd_complexMGF.mono fun z hz ↦ hStrip (abs_lt.mp ?_)
    exact (Complex.abs_re_le_norm z).trans_lt (by simpa [Metric.mem_ball] using hz)
  have hBa : AnalyticOnNhd ℂ (fun z ↦ (b n : ℂ) * U z) (Metric.ball 0 R) :=
    analyticOnNhd_const.mul hUa
  have hAa : AnalyticOnNhd ℂ A (Metric.ball 0 R) := hBa.add hVa
  have hQa : AnalyticOnNhd ℂ Q (Metric.ball 0 R) :=
    hMa.div (analyticOnNhd_cexp.comp hAa (mapsTo_univ _ _)) fun z _ ↦ Complex.exp_ne_zero (A z)
  have hQsmall (z : ℂ) (hz : z ∈ Metric.ball 0 R) : ‖Q z - 1‖ ≤ 1 / 2 :=
    (hn z hz).trans hSmall.le
  have hQslit (z : ℂ) (hz : z ∈ Metric.ball 0 R) : Q z ∈ Complex.slitPlane :=
    Complex.ball_one_subset_slitPlane
      (Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact (hQsmall z hz).trans_lt (by norm_num)))
  have hLa : AnalyticOnNhd ℂ L (Metric.ball 0 R) := fun z hz ↦ (hQa z hz).clog (hQslit z hz)
  have hExp : (fun z ↦ Complex.exp (A z + L z)) =ᶠ[𝓝 0] M := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hR] with z hz
    change Complex.exp (A z + Complex.log (Q z)) = M z
    rw [Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero (hQslit z hz))]
    change Complex.exp (A z) * (M z / Complex.exp (A z)) = M z
    rw [mul_comm, div_mul_cancel₀ _ (Complex.exp_ne_zero _)]
  have hM₀ : M 0 = 1 := by simp [M, complexMGF]
  have hDeriv := iteratedDeriv_log_of_eventually_exp
    ((hAa 0 h₀).add (hLa 0 h₀)) hM₀ hExp (j := j) (by omega)
  have hSum : iteratedDeriv j (A + L) 0 =
      (b n : ℂ) * iteratedDeriv j U 0 + iteratedDeriv j V 0 + iteratedDeriv j L 0 := by
    rw [iteratedDeriv_add (hAa 0 h₀).contDiffAt (hLa 0 h₀).contDiffAt]
    dsimp only [A]
    rw [iteratedDeriv_fun_add (hBa 0 h₀).contDiffAt (hVa 0 h₀).contDiffAt,
      iteratedDeriv_const_mul_field]
  change ‖iteratedDeriv j (fun z ↦ Complex.log (M z)) 0 -
    ((b n : ℂ) * iteratedDeriv j U 0 + iteratedDeriv j V 0)‖ ≤ _
  rw [hDeriv, hSum, add_sub_cancel_left, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hhpos n))]
  have hCircle (z : ℂ) (hz : z ∈ Metric.sphere 0 r) :
      ‖L z‖ ≤ (3 / 2 : ℝ) * (C * (h n)⁻¹) := by
    have hzR := Metric.closedBall_subset_ball hrR (Metric.sphere_subset_closedBall hz)
    have hLog := Complex.norm_log_one_add_half_le_self (hQsmall z hzR)
    rw [add_comm (1 : ℂ), sub_add_cancel] at hLog
    exact hLog.trans (mul_le_mul_of_nonneg_left (hn z hzR) (by norm_num))
  have hDisk := hLa.differentiableOn.diffContOnCl_ball (Metric.closedBall_subset_ball hrR)
  calc
    ‖iteratedDeriv j L 0‖ ≤ j.factorial * ((3 / 2 : ℝ) * (C * (h n)⁻¹)) / r ^ j :=
      Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hr hDisk hCircle
    _ = (j.factorial * ((3 / 2 : ℝ) * C) / r ^ j) * (h n)⁻¹ := by ring

end MathlibExt.Combinatorics.QuasiPowerHigherCumulantsWanted

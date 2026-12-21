/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.CatalanOddMultipleHarmonicDivTsum
import MathlibExt.NumberTheory.HyperharmonicEulerSumsCentralBinomOddHarmonicSubDivChooseHalfSqTsum
import MathlibExt.Analysis.SpecialFunctions.Gamma.PolygammaOne
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Catalan–odd harmonic sums at the half shift

The generating function for the central binomial sums is `B(1/2 - y, 1/2 - x)`.
After dividing by `π`, its mixed derivatives at the origin are periods: the logarithmic
derivative involves only differences of digamma values and higher polygamma values.
Two nonnegative series rearrangements identify the coefficients. Partial fractions then
introduce the extra Catalan denominator `n + 1`.
-/

namespace MetaMathlibExt

open Real Finset Filter
open scoped Topology

namespace CatalanHalfShift

noncomputable section

private abbrev A := eulerSumPeriodAlgebra

private lemma rat_mem (q : ℚ) : (q : ℂ) ∈ A := by
  simpa using A.algebraMap_mem q

private lemma div_nat_mem {z : ℂ} (hz : z ∈ A) (n : ℕ) : z / n ∈ A := by
  rw [div_eq_mul_inv]
  exact A.mul_mem hz (by simpa using rat_mem (n : ℚ)⁻¹)

private lemma zeta_mem (s : ℕ) (hs : 1 < s) : riemannZeta s ∈ A := by
  let k := s / 2
  have hk : s = 2 * k ∨ s = 2 * (k - 1) + 3 := by omega
  rcases hk with h | h
  · have hk0 : k ≠ 0 := by omega
    rw [h, Nat.cast_mul, Nat.cast_ofNat, riemannZeta_two_mul_nat hk0, pow_mul]
    apply div_nat_mem
    exact A.mul_mem (A.mul_mem (A.mul_mem (A.pow_mem (A.neg_mem A.one_mem) _)
      (A.pow_mem (by simp) _))
      (A.pow_mem generators_mem_eulerSumPeriodAlgebra.2.1 _)) (rat_mem _)
  · rw [h, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat]
    exact generators_mem_eulerSumPeriodAlgebra.2.2 _

private lemma psi_one_mem (n : ℕ) (hn : 0 < n) : iteratedDeriv n Complex.digamma 1 ∈ A := by
  rw [Complex.iteratedDeriv_digamma_one hn, ← Nat.cast_add_one]
  exact A.mul_mem (A.mul_mem (A.pow_mem (A.neg_mem A.one_mem) _) (A.natCast_mem _))
    (zeta_mem _ (by omega))

private lemma psi_diff_mem (n : ℕ) :
    iteratedDeriv n Complex.digamma 1 - iteratedDeriv n Complex.digamma (1 / 2) ∈ A := by
  by_cases hn : n = 0
  · rw [hn, iteratedDeriv_zero, Complex.digamma_one, Complex.digamma_one_half,
      show Complex.log 2 = ↑(Real.log 2) by norm_cast]
    rw [show -(Real.eulerMascheroniConstant : ℂ) -
        (-2 * (Real.log 2 : ℂ) - Real.eulerMascheroniConstant) = 2 * (Real.log 2 : ℂ) by ring]
    exact A.mul_mem (by simp) generators_mem_eulerSumPeriodAlgebra.1
  apply A.sub_mem (psi_one_mem n (by omega))
  rw [Complex.iteratedDeriv_digamma (by omega : 1 ≤ n) (by norm_num),
    (hasSum_one_div_nat_add_half_pow (n + 1) (by omega)).tsum_eq]
  exact A.mul_mem (A.mul_mem (A.pow_mem (A.neg_mem A.one_mem) _) (A.natCast_mem _))
    (A.mul_mem (A.sub_mem (A.pow_mem (by simp) _) A.one_mem)
      (zeta_mem _ (by omega)))

private lemma not_pole {z : ℂ} (hz : 0 < z.re) (m : ℕ) : z ≠ -↑m := by
  rintro rfl
  simp only [Complex.neg_re, Complex.natCast_re] at hz
  linarith [Nat.cast_nonneg (α := ℝ) m]

private def beta (x y : ℂ) :=
  Complex.Gamma (1 / 2 - y) * Complex.Gamma (1 / 2 - x) / Complex.Gamma (1 - x - y) / π

private def delta (x y : ℂ) := Complex.digamma (1 - x - y) - Complex.digamma (1 / 2 - y)

private lemma gamma_analytic (z : ℂ) (hz : 0 < z.re) :
    AnalyticAt ℂ (fun y => Complex.Gamma (z - y)) 0 := by
  exact (Complex.analyticAt_Gamma _ (not_pole (by simpa using hz : 0 < (z - 0).re))).fun_comp
    (analyticAt_const.sub analyticAt_id)

private lemma psi_analytic (z : ℂ) (hz : 0 < z.re) :
    AnalyticAt ℂ (fun y => Complex.digamma (z - y)) 0 := by
  exact (Complex.analyticAt_digamma _ (not_pole (by simpa using hz : 0 < (z - 0).re))).fun_comp
    (analyticAt_const.sub analyticAt_id)

private lemma beta_analytic {x : ℂ} (hx : x.re < 1 / 2) : AnalyticAt ℂ (beta x) 0 := by
  have h : 0 < (1 - x).re := by rw [Complex.sub_re, Complex.one_re]; linarith
  exact (((gamma_analytic (1 / 2) (by norm_num)).mul analyticAt_const).div
    (gamma_analytic (1 - x) h) (Complex.Gamma_ne_zero_of_re_pos (by simpa using h))).div
    analyticAt_const (by exact_mod_cast Real.pi_ne_zero)

private lemma beta_deriv {x : ℂ} (hx : x.re < 1 / 2) :
    deriv (beta x) =ᶠ[𝓝 0] fun y => beta x y * delta x y := by
  filter_upwards [((Complex.continuous_re.continuousAt (x := 0)).eventually
    (gt_mem_nhds (show (0 : ℂ).re < 1 / 2 by norm_num)))] with y hy
  change y.re < 1 / 2 at hy
  have h : 0 < (1 / 2 - y).re := by rw [Complex.sub_re]; norm_num; linarith
  have h' : 0 < (1 - x - y).re := by simp only [Complex.sub_re, Complex.one_re]; linarith
  have dg (a : ℂ) (ha : 0 < (a - y).re) : HasDerivAt (fun t => Complex.Gamma (a - t))
      (deriv Complex.Gamma (a - y) * (-1)) y :=
    (Complex.analyticAt_Gamma _ (not_pole ha)).differentiableAt.hasDerivAt.comp y
      ((hasDerivAt_id' y).const_sub a)
  have hne := Complex.Gamma_ne_zero_of_re_pos h'
  have hd := (((dg _ h).mul_const (Complex.Gamma (1 / 2 - x))).div (dg _ h') hne).div_const
    (π : ℂ)
  rw [show deriv (beta x) y = _ from hd.deriv]
  simp only [beta, delta, Complex.digamma_def, logDeriv_apply]
  have alg (a b c u v : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) :
      (u * -1 * c * b - a * c * (v * -1)) / b ^ 2 / π =
        a * c / b / π * (v / b - u / a) := by
    field_simp
    ring
  exact alg _ _ _ _ _ (Complex.Gamma_ne_zero_of_re_pos h) hne

private lemma beta_step {x : ℂ} (hx : x.re < 1 / 2) (n : ℕ) :
    iteratedDeriv (n + 1) (beta x) 0 = ∑ i ∈ range (n + 1),
      n.choose i * iteratedDeriv i (beta x) 0 * iteratedDeriv (n - i) (delta x) 0 := by
  have hd : AnalyticAt ℂ (delta x) 0 :=
    (psi_analytic (1 - x) (by rw [Complex.sub_re, Complex.one_re]; linarith)).sub
      (psi_analytic (1 / 2) (by norm_num))
  rw [iteratedDeriv_succ', (beta_deriv hx).iteratedDeriv_eq]
  exact iteratedDeriv_fun_mul (beta_analytic hx).contDiffAt hd.contDiffAt

private lemma delta_coeff {x : ℂ} (hx : x.re < 1 / 2) (n : ℕ) :
    iteratedDeriv n (delta x) 0 = (-1 : ℂ) ^ n *
      (iteratedDeriv n Complex.digamma (1 - x) - iteratedDeriv n Complex.digamma (1 / 2)) := by
  have h : 0 < (1 - x).re := by rw [Complex.sub_re, Complex.one_re]; linarith
  unfold delta
  rw [iteratedDeriv_fun_sub (psi_analytic (1 - x) h).contDiffAt
    (psi_analytic (1 / 2) (by norm_num)).contDiffAt, iteratedDeriv_comp_const_sub,
    iteratedDeriv_comp_const_sub]
  simp only [sub_zero, smul_eq_mul, mul_sub]

-- Membership is stable under the Leibniz recurrence for the derivatives of beta.
private def PeriodJet (f : ℂ → ℂ) : Prop :=
  AnalyticAt ℂ f 0 ∧ ∀ k, iteratedDeriv k f 0 ∈ A

private lemma jet_congr {f g : ℂ → ℂ} (hf : PeriodJet f) (h : f =ᶠ[𝓝 0] g) : PeriodJet g :=
  ⟨hf.1.congr h, fun k => h.iteratedDeriv_eq k ▸ hf.2 k⟩

private lemma jet_sum {n : ℕ} {f : ℕ → ℂ → ℂ} (hf : ∀ i ∈ range n, PeriodJet (f i)) :
    PeriodJet (fun x => ∑ i ∈ range n, f i x) := by
  refine ⟨analyticAt_fun_sum _ (fun i hi => (hf i hi).1), fun k => ?_⟩
  rw [iteratedDeriv_fun_sum (f := f) (fun i hi => (hf i hi).1.contDiffAt)]
  exact A.sum_mem fun i hi => (hf i hi).2 k

private lemma jet_mul {f g : ℂ → ℂ} (hf : PeriodJet f) (hg : PeriodJet g) :
    PeriodJet (fun x => f x * g x) := by
  refine ⟨hf.1.mul hg.1, fun k => ?_⟩
  rw [iteratedDeriv_fun_mul hf.1.contDiffAt hg.1.contDiffAt]
  exact A.sum_mem fun i _ => A.mul_mem (A.mul_mem (A.natCast_mem _) (hf.2 i)) (hg.2 _)

private lemma jet_scale {c : ℂ} (hc : c ∈ A) {f : ℂ → ℂ} (hf : PeriodJet f) :
    PeriodJet (fun x => c * f x) := by
  refine ⟨analyticAt_const.mul hf.1, fun k => ?_⟩
  rw [iteratedDeriv_const_mul_field]
  exact A.mul_mem hc (hf.2 k)

private lemma small_re : ∀ᶠ x : ℂ in 𝓝 0, x.re < 1 / 2 :=
  Complex.continuous_re.continuousAt.eventually (gt_mem_nhds (by norm_num))

private lemma delta_jet (n : ℕ) : PeriodJet (fun x => iteratedDeriv n (delta x) 0) := by
  have ha : AnalyticAt ℂ (iteratedDeriv n Complex.digamma) 1 := by
    induction n with
    | zero => exact Complex.analyticAt_digamma _ (not_pole (by norm_num))
    | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv
  have hb : AnalyticAt ℂ (fun x => iteratedDeriv n Complex.digamma (1 - x)) 0 := by
    apply AnalyticAt.fun_comp _ (analyticAt_const.sub analyticAt_id)
    simpa using ha
  refine jet_congr (jet_scale (A.pow_mem (A.neg_mem A.one_mem) n)
    (f := fun x => iteratedDeriv n Complex.digamma (1 - x) -
      iteratedDeriv n Complex.digamma (1 / 2)) ⟨hb.sub analyticAt_const, ?_⟩) ?_
  · intro k
    rw [iteratedDeriv_fun_sub hb.contDiffAt analyticAt_const.contDiffAt,
      iteratedDeriv_comp_const_sub, iteratedDeriv_const]
    by_cases hk : k = 0
    · simpa [hk] using psi_diff_mem n
    simp only [hk, ↓reduceIte, sub_zero, smul_eq_mul]
    rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, ← Function.iterate_add_apply,
      ← iteratedDeriv_eq_iterate]
    exact A.mul_mem (A.pow_mem (A.neg_mem A.one_mem) _) (psi_one_mem _ (by omega))
  · exact small_re.mono fun x hx => (delta_coeff hx n).symm

private lemma beta_origin : beta 0 0 = 1 := by
  have h : Complex.Gamma (1 / 2) = (Real.sqrt π : ℂ) := by
    rw [← Real.Gamma_one_half_eq, ← Complex.Gamma_ofReal]
    norm_num
  simp only [beta, sub_zero, h, ← pow_two, ← Complex.ofReal_pow, Real.sq_sqrt Real.pi_pos.le,
    Complex.Gamma_one, div_one, div_self (by exact_mod_cast Real.pi_ne_zero : (π : ℂ) ≠ 0)]

private lemma beta_jet_zero : PeriodJet (beta 0) := by
  have h0 : (0 : ℂ).re < 1 / 2 := by norm_num
  refine ⟨beta_analytic h0, fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [iteratedDeriv_zero, beta_origin]; exact A.one_mem
    | succ n =>
      rw [beta_step h0]
      apply A.sum_mem
      intro i hi
      exact A.mul_mem (A.mul_mem (A.natCast_mem _) (ih i (mem_range.mp hi)))
        (by simpa only [iteratedDeriv_zero] using (delta_jet (n - i)).2 0)

private lemma beta_jet (p : ℕ) : PeriodJet (fun x => iteratedDeriv p (beta x) 0) := by
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    cases p with
    | zero =>
      apply jet_congr beta_jet_zero
      exact Eventually.of_forall fun x => by simp [beta, mul_comm]
    | succ p =>
      refine jet_congr (jet_sum (n := p + 1) (f := fun i x =>
        p.choose i * iteratedDeriv i (beta x) 0 * iteratedDeriv (p - i) (delta x) 0) ?_)
        (small_re.mono fun x hx => (beta_step hx p).symm)
      intro i hi
      exact jet_mul (jet_scale (A.natCast_mem _) (ih i (mem_range.mp hi))) (delta_jet _)

-- An identity for positive real arguments already determines the complex Taylor coefficients.
private lemma coeff_eq {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (a : ℕ → ℝ)
    (h : ∀ x : ℝ, 0 < x → x < 1 / 2 → HasSum (fun k => (a k : ℂ) * (x : ℂ) ^ k) (f x))
    (k : ℕ) : (a k : ℂ) = iteratedDeriv k f 0 / k.factorial := by
  let p := FormalMultilinearSeries.ofScalars ℂ (fun i => (a i : ℂ))
  have hr : 0 < p.radius := by
    have hb : ((1 / 4 : NNReal) : ENNReal) ≤ p.radius := by
      apply p.le_radius_of_summable
      simpa only [p, FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4),
        NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using
        (h (1 / 4) (by norm_num) (by norm_num)).summable.norm
    exact lt_of_lt_of_le (by positivity) hb
  have hp : HasFPowerSeriesAt p.sum p 0 := ⟨_, p.hasFPowerSeriesOnBall hr⟩
  have ht : Tendsto Complex.ofReal (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (Complex.continuous_ofReal.tendsto (0 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact Complex.ofReal_ne_zero.mpr (ne_of_gt hx)
  have he : p.sum =ᶠ[𝓝 0] f := by
    apply (hp.analyticAt.frequently_eq_iff_eventually_eq hf).mp
    apply ht.frequently
    apply Eventually.frequently
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with x hx hx'
    exact (FormalMultilinearSeries.ofScalars_sum_eq (fun i => (a i : ℂ)) (x : ℂ)).trans
      (h x hx hx').tsum_eq
  exact congrFun (FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ
    ((hp.congr he).eq_formalMultilinearSeries hf.hasFPowerSeriesAt)) k

-- Tonelli for a table of nonnegative coefficients, followed by extraction at zero.
private lemma extract {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (u : ℕ → ℕ → ℝ)
    (hu : ∀ n k, 0 ≤ u n k)
    (h : ∀ x : ℝ, 0 < x → x < 1 / 2 → ∃ g : ℕ → ℝ,
      (∀ n, HasSum (fun k => u n k * x ^ k) (g n)) ∧ Summable g ∧
      ((∑' n, g n : ℝ) : ℂ) = f x) (k : ℕ) :
    Summable (fun n => u n k) ∧
      ((∑' n, u n k : ℝ) : ℂ) = iteratedDeriv k f 0 / k.factorial := by
  have swap (x : ℝ) (hx : 0 < x) (hx' : x < 1 / 2) :
      Summable (fun n => u n k) ∧
      HasSum (fun j => ((∑' n, u n j : ℝ) : ℂ) * (x : ℂ) ^ j) (f x) := by
    obtain ⟨g, hg, hs, he⟩ := h x hx hx'
    let v := fun n j => u n j * x ^ j
    have hv : Summable (Function.uncurry v) := by
      refine (summable_prod_of_nonneg (fun p => mul_nonneg (hu p.1 p.2)
        (pow_nonneg hx.le p.2))).mpr ⟨fun n => (hg n).summable, ?_⟩
      exact hs.congr fun n => (hg n).tsum_eq.symm
    refine ⟨(summable_mul_right_iff (pow_ne_zero k hx.ne')).mp (hv.prod_symm.prod_factor k), ?_⟩
    have hh : HasSum (fun j => ∑' n, v n j) (∑' n, g n) := by
      apply hv.prod_symm.prod.hasSum_iff.mpr
      exact hv.tsum_comm.trans (tsum_congr fun n => (hg n).tsum_eq)
    rw [← he]
    simpa only [v, tsum_mul_right, Complex.ofReal_mul, Complex.ofReal_pow] using
      Complex.hasSum_ofReal.mpr hh
  exact ⟨(swap (1 / 4) (by norm_num) (by norm_num)).1,
    coeff_eq hf (fun j => ∑' n, u n j) (fun x hx hx' => (swap x hx hx').2) k⟩

private lemma geometric (a b t : ℝ) (ht : 0 < t) (htb : t < b) :
    HasSum (fun p : ℕ => a / b ^ (p + 1) * t ^ p) (a / (b - t)) := by
  have hb := ht.trans htb
  have hs := (hasSum_geometric_of_lt_one (by positivity : 0 ≤ t / b)
    ((div_lt_one hb).mpr htb)).mul_left (a / b)
  rw [show a / b * (1 - t / b)⁻¹ = a / (b - t) by field_simp] at hs
  refine hs.congr_fun fun p => ?_
  rw [div_pow, pow_succ]
  ring

-- First expand the reciprocal denominator, holding the multichoose parameter fixed.
private lemma multichoose_power (x : ℝ) (hx : 0 < x) (hx' : x < 1 / 2) (p : ℕ) :
    Summable (fun n : ℕ => Ring.multichoose (1 / 2 + x) n / ((n : ℝ) + 1 / 2) ^ (p + 1)) ∧
      ((∑' n : ℕ, Ring.multichoose (1 / 2 + x) n / ((n : ℝ) + 1 / 2) ^ (p + 1) : ℝ) : ℂ) =
        π * iteratedDeriv p (beta x) 0 / p.factorial := by
  have ha : AnalyticAt ℂ (fun y => (π : ℂ) * beta x y) 0 :=
    analyticAt_const.mul (beta_analytic hx')
  rw [← iteratedDeriv_const_mul_field (x := 0) (π : ℂ) (beta x)]
  refine extract ha (fun n j => Ring.multichoose (1 / 2 + x) n /
    ((n : ℝ) + 1 / 2) ^ (j + 1)) (fun n j =>
      div_nonneg (multichoose_nonnegative _ (by positivity) _) (by positivity)) ?_ p
  intro y hy hy'
  have hs := multichoose_beta_hasSum (1 / 2 + x) (1 / 2 - y) (by positivity)
    (by linarith) (by linarith)
  refine ⟨_, ?_, hs.summable, ?_⟩
  · intro n
    rw [← add_sub_assoc]
    exact geometric _ _ _ hy (by linarith [Nat.cast_nonneg (α := ℝ) n])
  · rw [hs.tsum_eq, realBeta, beta, mul_div_cancel₀ _ (by exact_mod_cast Real.pi_ne_zero :
      (π : ℂ) ≠ 0), Complex.ofReal_div, Complex.ofReal_mul, ← Complex.Gamma_ofReal,
      ← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal]
    push_cast
    rw [show (1 : ℂ) - (1 / 2 + x) = 1 / 2 - x by ring,
      show (1 : ℂ) / 2 - y + (1 / 2 - x) = 1 - x - y by ring]

private def weight (n k : ℕ) : ℝ := Ring.multichoose (1 / 2 : ℝ) n * oddMultipleHarmonic k n

private lemma weight_nonneg (n k : ℕ) : 0 ≤ weight n k := by
  refine mul_nonneg (multichoose_nonnegative _ (by norm_num) n) (sum_nonneg fun s hs =>
    prod_nonneg fun i hi => inv_nonneg.mpr ?_)
  have h : (1 : ℝ) ≤ i := by exact_mod_cast (mem_Icc.mp ((mem_powersetCard.mp hs).1 hi)).1
  linarith

-- Expanding the finite product by subsets produces the odd multiple harmonic numbers.
private lemma weight_series (n : ℕ) (x : ℝ) :
    HasSum (fun k => weight n k * x ^ k) (Ring.multichoose (1 / 2 + x) n) := by
  have he : (∑ k ∈ range (n + 1), oddMultipleHarmonic k n * x ^ k) =
      ∏ i ∈ Icc 1 n, (1 + ((i : ℝ) - 1 / 2)⁻¹ * x) := by
    rw [prod_one_add, sum_powerset, Nat.card_Icc, Nat.add_sub_cancel]
    apply sum_congr rfl
    intro k _
    rw [oddMultipleHarmonic, sum_mul]
    apply sum_congr rfl
    intro s hs
    rw [prod_mul_distrib, prod_const, (mem_powersetCard.mp hs).2]
  have hs : HasSum (fun k => oddMultipleHarmonic k n * x ^ k)
      (∏ i ∈ Icc 1 n, (1 + ((i : ℝ) - 1 / 2)⁻¹ * x)) := by
    rw [← he]
    apply hasSum_sum_of_ne_finset_zero
    intro k hk
    rw [oddMultipleHarmonic_of_lt (by simp only [mem_range] at hk; omega), zero_mul]
  have hprod : Ring.multichoose (1 / 2 : ℝ) n *
      (∏ i ∈ Icc 1 n, (1 + ((i : ℝ) - 1 / 2)⁻¹ * x)) = Ring.multichoose (1 / 2 + x) n := by
    rw [show Icc 1 n = Ico 1 (n + 1) by ext; simp, prod_Ico_eq_prod_range,
      Nat.add_sub_cancel, multichoose_product, multichoose_product, div_mul_eq_mul_div,
      ← prod_mul_distrib]
    congr 1
    apply prod_congr rfl
    intro i _
    push_cast
    rw [show (1 : ℝ) + i - 1 / 2 = 1 / 2 + i by ring]
    field_simp
    ring
  simpa only [weight, mul_assoc, hprod] using (hs.mul_left (Ring.multichoose (1 / 2 : ℝ) n))

private lemma weight_extract {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (d : ℕ → ℝ)
    (hd : ∀ n, 0 ≤ d n)
    (h : ∀ x : ℝ, 0 < x → x < 1 / 2 →
      Summable (fun n => Ring.multichoose (1 / 2 + x) n / d n) ∧
        ((∑' n, Ring.multichoose (1 / 2 + x) n / d n : ℝ) : ℂ) = f x) (k : ℕ) :
    Summable (fun n => weight n k / d n) ∧
      ((∑' n, weight n k / d n : ℝ) : ℂ) = iteratedDeriv k f 0 / k.factorial := by
  refine extract hf (fun n j => weight n j / d n)
    (fun n j => div_nonneg (weight_nonneg _ _) (hd n)) ?_ k
  intro x hx hx'
  refine ⟨_, ?_, h x hx hx'⟩
  intro n
  simpa only [div_mul_eq_mul_div] using (weight_series n x).div_const (d n)

private lemma weight_half (k p : ℕ) :
    Summable (fun n => weight n k / ((n : ℝ) + 1 / 2) ^ (p + 1)) ∧
      ∃ z ∈ A, ((∑' n, weight n k / ((n : ℝ) + 1 / 2) ^ (p + 1) : ℝ) : ℂ) = π * z := by
  let g := fun x => iteratedDeriv p (beta x) 0
  have hg : PeriodJet g := beta_jet p
  have ha : AnalyticAt ℂ (fun x => (π : ℂ) * g x / p.factorial) 0 :=
    (analyticAt_const.mul hg.1).div analyticAt_const (by exact_mod_cast p.factorial_ne_zero)
  obtain ⟨hs, he⟩ := weight_extract ha (fun n => ((n : ℝ) + 1 / 2) ^ (p + 1))
    (fun n => by positivity) (fun x hx hx' => multichoose_power x hx hx' p) k
  refine ⟨hs, _, div_nat_mem (div_nat_mem (hg.2 k) p.factorial) k.factorial, ?_⟩
  rw [he, iteratedDeriv_div_const, iteratedDeriv_const_mul_field]
  ring

private lemma weight_one (k : ℕ) :
    Summable (fun n => weight n k / ((n : ℝ) + 1)) ∧
      ((∑' n, weight n k / ((n : ℝ) + 1) : ℝ) : ℂ) = 2 ^ (k + 1) := by
  have ha : AnalyticAt ℂ (fun x : ℂ => 1 / (1 / 2 - x)) 0 :=
    analyticAt_const.div (analyticAt_const.sub analyticAt_id) (by norm_num)
  have h (x : ℝ) (hx : 0 < x) (hx' : x < 1 / 2) :
      Summable (fun n => Ring.multichoose (1 / 2 + x) n / ((n : ℝ) + 1)) ∧
      ((∑' n, Ring.multichoose (1 / 2 + x) n / ((n : ℝ) + 1) : ℝ) : ℂ) = 1 / (1 / 2 - x) := by
    have hs := multichoose_beta_hasSum (1 / 2 + x) 1 (by positivity) (by linarith) zero_lt_one
    refine ⟨hs.summable, ?_⟩
    have hb : 0 < 1 / 2 - x := by linarith
    rw [hs.tsum_eq, realBeta, show (1 : ℝ) - (1 / 2 + x) = 1 / 2 - x by ring,
      Real.Gamma_one, one_mul, add_comm 1, Real.Gamma_add_one hb.ne',
      mul_comm (1 / 2 - x), ← div_div, div_self (Real.Gamma_pos_of_pos hb).ne']
    push_cast
    rfl
  obtain ⟨hs, he⟩ := weight_extract ha (fun n => (n : ℝ) + 1) (fun n => by positivity) h k
  refine ⟨hs, he.trans ?_⟩
  have hc := coeff_eq ha (fun j => (2 : ℝ) ^ (j + 1)) (by
    intro x hx hx'
    have hgeom := Complex.hasSum_ofReal.mpr (geometric 1 (1 / 2) x hx hx')
    simpa only [one_div, inv_pow, inv_inv, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_inv, Complex.ofReal_sub, Complex.ofReal_ofNat] using hgeom) k
  simpa only [Complex.ofReal_pow, Complex.ofReal_ofNat] using hc.symm

private def term (k p n : ℕ) :=
  (catalan n : ℝ) * oddMultipleHarmonic k n / (4 ^ n * ((n : ℝ) + 1 / 2) ^ p)

private lemma term_eq (k p n : ℕ) :
    term k p n = weight n k / (n + 1 : ℝ) / ((n : ℝ) + 1 / 2) ^ p := by
  have hc : ((2 * n).choose n : ℝ) = (n + 1 : ℝ) * catalan n := by
    exact_mod_cast (succ_mul_catalan_eq_centralBinom n).symm
  rw [term, weight, multichoose_half, hc]
  field_simp

private lemma result (k p : ℕ) : Summable (term k p) ∧
    ∃ x ∈ A, ((∑' n, term k p n : ℝ) : ℂ) - (-2) ^ p * 2 ^ (k + 1) = π * x := by
  induction p with
  | zero =>
    obtain ⟨hs, he⟩ := weight_one k
    have h : term k 0 = fun n => weight n k / ((n : ℝ) + 1) := by
      funext n
      rw [term_eq, pow_zero, div_one]
    rw [h, he]
    exact ⟨hs, 0, A.zero_mem, by ring⟩
  | succ p ih =>
    obtain ⟨hs, x, hx, he⟩ := ih
    obtain ⟨ht, z, hz, ht'⟩ := weight_half k p
    have h : term k (p + 1) = fun n =>
        2 * (weight n k / ((n : ℝ) + 1 / 2) ^ (p + 1) - term k p n) := by
      funext n
      rw [term_eq, term_eq, pow_succ]
      field_simp
      ring
    rw [h]
    refine ⟨(ht.sub hs).mul_left 2, 2 * (z - x), A.mul_mem (by simp) (A.sub_mem hz hx), ?_⟩
    rw [tsum_mul_left, ht.tsum_sub hs, Complex.ofReal_mul, Complex.ofReal_sub,
      Complex.ofReal_ofNat, ht', pow_succ (-2)]
    linear_combination -2 * he

end

end CatalanHalfShift

/-- **Catalan–odd harmonic sums at the shift $1/2$.** Let $k \ge 0$ and $p \ge 1$ be integers,
let $C_n$ denote the $n$-th Catalan number and $O_n(k)$ the depth-$k$ odd harmonic number, and
let $A = \mathbb{Q}[\log 2, \pi^2, \zeta(3), \zeta(5), \ldots] \subseteq \mathbb{C}$ be the Euler
sum period algebra. Then the series
$$S = \sum_{n \ge 0} \frac{C_n O_n(k)}{4^n (n + 1/2)^p}$$
converges, and $S - (-2)^p 2^{k+1} = \pi x$ for some $x \in A$.

The terms with $n < k$ vanish, since $O_n(k) = 0$ for $n < k$.

Source: Paul Thomas Young, *Parametric Euler Sums of Generalized Hyperharmonic Numbers*,
INTEGERS 26 (2026), Article A81, Corollary 8 (`integers-2026-A81-cor-8`). -/
public theorem catalan_oddMultipleHarmonic_half_sum_sub_mem_pi_mul (k p : ℕ)
    (hp : 0 < p) :
    Summable (fun n : ℕ => (catalan n : ℝ) * oddMultipleHarmonic k n /
        (4 ^ n * ((n : ℝ) + 1 / 2) ^ p)) ∧
      ∃ x ∈ eulerSumPeriodAlgebra,
        ((∑' n : ℕ, (catalan n : ℝ) * oddMultipleHarmonic k n /
          (4 ^ n * ((n : ℝ) + 1 / 2) ^ p) : ℝ) : ℂ) - (-2) ^ p * 2 ^ (k + 1) = π * x := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  exact CatalanHalfShift.result k (q + 1)

end MetaMathlibExt

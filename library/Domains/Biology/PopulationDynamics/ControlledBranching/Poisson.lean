/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationDynamics.ControlledBranching.Transforms
public import Mathlib.Probability.Moments.ComplexMGF
public import Mathlib.Probability.Distributions.Binomial
import Domains.Biology.PopulationGenetics.Haldane
import MathlibExt.Probability.Percolation.TreePercolation
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Poisson-offspring obstruction

A binomial number of Poisson families has an entire moment generating function. Its
complex zeros detect which convolution roots can be probability laws. The analytic
criterion below is derived here.

## References

* Peter Braunsteins, Sophie Hautphenne and James Kerlidis, *Linking population-size-dependent
  and controlled branching processes*, Stochastic Processes and their Applications 181 (2025),
  104556, <https://doi.org/10.1016/j.spa.2024.104556>, Proposition 3.7 in arXiv:2308.01150
  (not read; unverified).
-/

public section

namespace Domains.Biology.PopulationDynamics.ControlledBranching

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

private lemma simple_zero {p r : ℝ} (hp : 0 < p) (hp' : p < 1) (hr : 0 < r) :
    let F := fun w : ℂ => 1 - (p : ℂ) + p * Complex.exp (r * (Complex.exp w - 1))
    ∃ w, analyticOrderNatAt F w = 1 := by
  intro F
  let u := (p - 1) / p
  have hu : u < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hp') hp
  have hu' : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  let v := 1 + Complex.log u / r
  have hv : (r : ℂ) * (v - 1) = Complex.log u := by
    unfold v
    field_simp
    ring
  have hv' : v ≠ 0 := by
    intro h
    rw [h, zero_sub, mul_neg, mul_one] at hv
    have e := Complex.exp_log hu'
    rw [← hv, ← Complex.ofReal_neg, ← Complex.ofReal_exp] at e
    exact hu.not_ge ((Complex.ofReal_injective e) ▸ (Real.exp_pos (-r)).le)
  let w := Complex.log v
  have hw : F w = 0 := by
    unfold F w
    rw [Complex.exp_log hv', hv, Complex.exp_log hu']
    unfold u
    push_cast
    have hpC := Complex.ofReal_ne_zero.mpr hp.ne'
    field_simp
    ring
  have ha : AnalyticAt ℂ F w := by
    unfold F
    fun_prop
  have hd := (((((Complex.hasDerivAt_exp w).sub_const 1).const_mul (r : ℂ)).cexp).const_mul
    (p : ℂ)).const_add (1 - (p : ℂ))
  have hn : deriv F w ≠ 0 := by
    rw [show deriv F w = _ from hd.deriv]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne')
      (mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero hr' (Complex.exp_ne_zero _)))
  exact ⟨w, by simp [analyticOrderNatAt, ha.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hw hn]⟩

/-- If an `n`th power of a moment generating function equals the moment generating function
of a binomial number of Poisson families on the real line, with positive Poisson rate `r`,
`0 < p < 1` and `n > 0`, then `n` divides the number `m` of binomial trials. -/
theorem dvd_of_mgf_pow {n m : ℕ} {p r : ℝ} {ν : Measure ℕ} (hn : 0 < n)
    (hp : 0 < p) (hp' : p < 1) (hr : 0 < r)
    (h : ∀ t : ℝ, mgf (fun k : ℕ => (k : ℝ)) ν t ^ n =
      (1 - p + p * Real.exp (r * (Real.exp t - 1))) ^ m) : n ∣ m := by
  let X := fun k : ℕ => (k : ℝ)
  let F := fun w : ℂ => 1 - (p : ℂ) + p * Complex.exp (r * (Complex.exp w - 1))
  have he : integrableExpSet X ν = univ := by
    refine eq_univ_of_forall fun t => ?_
    by_contra ht
    have hzero : mgf X ν t = 0 := integral_undef ht
    have hne : 0 < 1 - p + p * Real.exp (r * (Real.exp t - 1)) :=
      add_pos (sub_pos.mpr hp') (mul_pos hp (Real.exp_pos _))
    exact (pow_pos hne m).ne' ((h t).symm.trans (by rw [show mgf _ ν t = 0 from hzero,
      zero_pow hn.ne']))
  have hX : AnalyticOnNhd ℂ (complexMGF X ν) univ :=
    fun _ _ => analyticAt_complexMGF (by simp [he])
  have hF : AnalyticOnNhd ℂ F univ := by
    intro x _
    unfold F
    fun_prop
  have heq : complexMGF X ν ^ n = F ^ m := by
    apply AnalyticOnNhd.eq_of_frequently_eq (z₀ := ((0 : ℝ) : ℂ))
      (fun z hz => (hX z hz).pow n) (fun z hz => (hF z hz).pow m)
    have ht : Tendsto Complex.ofReal (𝓝[≠] (0 : ℝ)) (𝓝[≠] ((0 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin
        (fun _ hx hxy => hx (Complex.ofReal_injective hxy))
    refine ht.frequently_map (p := fun _ => True) _ (fun t _ => ?_) (.of_forall fun _ => trivial)
    rw [Pi.pow_apply, Pi.pow_apply, complexMGF_ofReal, ← Complex.ofReal_pow]
    simp only [F, X, h t, Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_sub,
      Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_exp]
  obtain ⟨w, hw⟩ := simple_zero hp hp' hr
  have ord := congrArg (fun g : ℂ → ℂ => analyticOrderNatAt g w) heq
  rw [analyticOrderNatAt_pow (hX w (mem_univ _)), analyticOrderNatAt_pow (hF w (mem_univ _)),
    show analyticOrderNatAt F w = 1 from hw, smul_eq_mul, smul_eq_mul, mul_one] at ord
  exact ⟨_, ord.symm⟩

open scoped NNReal
open MathlibExt.Biology.PopulationGenetics.Haldane (pgf_poissonMeasure)
open MathlibExt.Probability StatMech.Percolation

/-- The random sum of a binomial number of Poisson families can split into `n > 0` i.i.d.
counts only if `n` divides the number of binomial trials, provided the Poisson rate is
positive and the success probability lies strictly between zero and one. -/
theorem dvd_of_poisson_split {n m : ℕ} {p : unitInterval} {r : ℝ≥0}
    (hn : 0 < n) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1) (hr : 0 < (r : ℝ))
    (h : Splits n ((binomial m p).bind (poissonMeasure r).convPow)) : n ∣ m := by
  obtain ⟨ν, hν, he⟩ := h
  refine dvd_of_mgf_pow (ν := ν) hn hp hp' hr fun t => ?_
  have hmgf : mgf (fun k : ℕ => (k : ℝ)) ν t = pgf id ν (Real.exp t) := by
    unfold mgf pgf
    apply integral_congr_ae
    exact ae_of_all _ fun k => by simpa only [id_eq, mul_comm t] using Real.exp_nat_mul t k
  have hi : Integrable (fun k : ℕ => Real.exp t ^ k) (poissonMeasure r) := by
    by_contra hni
    have hz : pgf id (poissonMeasure r) (Real.exp t) = 0 := integral_undef hni
    rw [pgf_poissonMeasure] at hz
    exact Real.exp_ne_zero _ hz
  rw [hmgf, ← pgf_convPow ν n (Real.exp_pos _).le, ← he,
    pgf_compound _ _ (Real.exp_pos _).le hi, pgf_poissonMeasure, pgf_binomial_eq_treeGF, treeGF]

/-- A binomial count splits into `n` i.i.d. counts whenever `n` divides the trial count. -/
theorem binomial_splits {n m : ℕ} (h : n ∣ m) (p : unitInterval) : Splits n (binomial m p) := by
  obtain ⟨k, rfl⟩ := h
  have := Measure.isProbabilityMeasure_convPow (ν := binomial k p) n
  refine ⟨binomial k p, inferInstance, eq_of_pgf fun s hs => ?_⟩
  rw [pgf_convPow _ _ hs.1, pgf_binomial_eq_treeGF, pgf_binomial_eq_treeGF, treeGF, treeGF,
    Nat.mul_comm, pow_mul]

end Domains.Biology.PopulationDynamics.ControlledBranching

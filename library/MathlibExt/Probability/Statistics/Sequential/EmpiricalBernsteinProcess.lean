/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.Probability.Martingale.Basic
public import MathlibExt.Probability.Statistics.Sequential.EmpiricalBernsteinFactor

/-!
# The empirical-Bernstein supermartingale

Observations $X_i$ in $[a, b]$, adapted with a delay of one step, and forecasts $\hat X_i$ in
$[a, b]$, predictable, give the exponential process of Howard, Ramdas, McAuliffe and Sekhon's
empirical-Bernstein confidence sequence.

## Main statements

* `MathlibExt.Probability.Statistics.empiricalBernstein_supermartingale_of_factor`: the process
  is a supermartingale for every coefficient of the squared errors that satisfies the one-step
  bound $\exp(\lambda x - \psi x^2) \le 1 + \lambda x$ for $x \ge -(b - a)$.
* `MathlibExt.Probability.Statistics.empiricalBernstein_supermartingale`: the same with the
  coefficient $\psi_{E,c}(\lambda)$ (`empiricalBernsteinPsi`) at $c = b - a$, for $\lambda > 0$
  with $c\lambda < 1$.

## References

* S. R. Howard, A. Ramdas, J. McAuliffe and J. Sekhon, *Time-uniform, nonparametric,
  nonasymptotic confidence sequences*, Ann. Statist. 49 (2021); arXiv:1810.08240v9, Theorem 4
  and Appendix A.8.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ProbabilityTheory

namespace MathlibExt.Probability.Statistics

variable {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ m0} {X P : ℕ → Ω → ℝ}

private lemma ebp_exp_step_le {a b l ψ x c p : ℝ}
    (hfac : ∀ y : ℝ, -(b - a) ≤ y → Real.exp (l * y - ψ * y ^ 2) ≤ 1 + l * y)
    (hx : a ≤ x) (hp : p ≤ b) :
    Real.exp (l * (x - c) - ψ * (x - p) ^ 2) ≤ Real.exp (l * (p - c)) * (1 + l * (x - p)) := by
  have h := hfac (x - p) (by linarith)
  calc Real.exp (l * (x - c) - ψ * (x - p) ^ 2)
      = Real.exp (l * (p - c)) * Real.exp (l * (x - p) - ψ * (x - p) ^ 2) := by
        rw [← Real.exp_add]
        congr 1
        ring
    _ ≤ Real.exp (l * (p - c)) * (1 + l * (x - p)) :=
        mul_le_mul_of_nonneg_left h (Real.exp_nonneg _)

private lemma ebp_exp_mul_one_add_le_one (l p c : ℝ) :
    Real.exp (l * (p - c)) * (1 + l * (c - p)) ≤ 1 := by
  have h := Real.add_one_le_exp (l * (c - p))
  calc Real.exp (l * (p - c)) * (1 + l * (c - p))
      ≤ Real.exp (l * (p - c)) * Real.exp (l * (c - p)) :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.exp_nonneg _)
    _ = 1 := by
        rw [← Real.exp_add, show l * (p - c) + l * (c - p) = 0 by ring, Real.exp_zero]

private lemma ebp_mul_sub_le {a b l x c : ℝ} (hx : x ∈ Set.Icc a b) (hc : c ∈ Set.Icc a b) :
    l * (x - c) ≤ |l| * (b - a) := by
  have h : |x - c| ≤ b - a :=
    abs_sub_le_iff.2 ⟨by linarith [hx.2, hc.1], by linarith [hx.1, hc.2]⟩
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

private lemma ebp_step_arg_le {a b l ψ x c p : ℝ} (hx : x ∈ Set.Icc a b)
    (hc : c ∈ Set.Icc a b) (hp : p ∈ Set.Icc a b) :
    l * (x - c) - ψ * (x - p) ^ 2 ≤ |l| * (b - a) + |ψ| * (b - a) ^ 2 := by
  have e1 := ebp_mul_sub_le (l := l) hx hc
  have h2 : (x - p) ^ 2 ≤ (b - a) ^ 2 :=
    sq_le_sq' (by linarith [hx.1, hp.2]) (by linarith [hx.2, hp.1])
  have e2 : -(ψ * (x - p) ^ 2) ≤ |ψ| * (b - a) ^ 2 := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul, abs_of_nonneg (sq_nonneg (x - p))]
    exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
  linarith

/-- **Empirical-Bernstein supermartingale from a one-step bound.** Let $\mu$ be a probability
measure with a filtration $(\mathcal{F}_n)_{n \ge 0}$, and let $a, b, \lambda, \psi$ be real
numbers such that $\exp(\lambda x - \psi x^2) \le 1 + \lambda x$ for every real $x \ge -(b - a)$.
Let $(X_i)_{i \ge 0}$ and $(\hat X_i)_{i \ge 0}$ be real random variables such that each $X_i$ is
$\mathcal{F}_{i+1}$-measurable, each $\hat X_i$ is $\mathcal{F}_i$-measurable, and
$X_i \in [a, b]$ and $\hat X_i \in [a, b]$ almost surely. Write
$S_n = \sum_{i < n} (X_i - \mathbb{E}[X_i \mid \mathcal{F}_i])$ and
$V_n = \sum_{i < n} (X_i - \hat X_i)^2$. Then the process $M_n = \exp(\lambda S_n - \psi V_n)$
is a supermartingale for $(\mathcal{F}_n)$ under $\mu$: each $M_n$ is
$\mathcal{F}_n$-measurable and integrable, and $\mathbb{E}[M_k \mid \mathcal{F}_n] \le M_n$
almost surely whenever $n \le k$.

Source: S. R. Howard, A. Ramdas, J. McAuliffe and J. Sekhon, *Time-uniform, nonparametric,
nonasymptotic confidence sequences*, Ann. Statist. 49(2), 1055–1080 (2021),
DOI 10.1214/20-AOS1991. [arXiv:1810.08240v9](https://arxiv.org/pdf/1810.08240v9),
Appendix A.8,
proof of Theorem 4, displays (89) and (90) (states the supermartingale property for
$[a, b] = [0, 1]$, $\lambda \in [0, 1)$ and the coefficient $\psi_E(\lambda)$ with $c = 1$); the
source does not state the form with a general coefficient satisfying the one-step bound. -/
theorem empiricalBernstein_supermartingale_of_factor {a b l ψ : ℝ}
    (hfac : ∀ x : ℝ, -(b - a) ≤ x → Real.exp (l * x - ψ * x ^ 2) ≤ 1 + l * x)
    (hX : ∀ i, StronglyMeasurable[ℱ (i + 1)] (X i)) (hP : ∀ i, StronglyMeasurable[ℱ i] (P i))
    (hXb : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc a b) (hPb : ∀ i, ∀ᵐ ω ∂μ, P i ω ∈ Set.Icc a b) :
    Supermartingale (fun n ω => Real.exp (l * (∑ i ∈ Finset.range n, (X i ω - (μ[X i | ℱ i]) ω))
      - ψ * (∑ i ∈ Finset.range n, (X i ω - P i ω) ^ 2))) ℱ μ := by
  have hXm : ∀ i, StronglyMeasurable (X i) := fun i => (hX i).mono (ℱ.le (i + 1))
  have hPm : ∀ i, StronglyMeasurable (P i) := fun i => (hP i).mono (ℱ.le i)
  have hCm : ∀ i, StronglyMeasurable[ℱ i] (μ[X i | ℱ i]) := fun _ => stronglyMeasurable_condExp
  have hXi : ∀ i, Integrable (X i) μ := fun i =>
    Integrable.of_mem_Icc a b (hXm i).measurable.aemeasurable (hXb i)
  have hPi : ∀ i, Integrable (P i) μ := fun i =>
    Integrable.of_mem_Icc a b (hPm i).measurable.aemeasurable (hPb i)
  have hCb : ∀ i, ∀ᵐ ω ∂μ, (μ[X i | ℱ i]) ω ∈ Set.Icc a b := by
    intro i
    have hlo : μ[(fun _ => a) | ℱ i] ≤ᵐ[μ] μ[X i | ℱ i] :=
      condExp_mono (integrable_const a) (hXi i) (by filter_upwards [hXb i] with ω h using h.1)
    have hhi : μ[X i | ℱ i] ≤ᵐ[μ] μ[(fun _ => b) | ℱ i] :=
      condExp_mono (hXi i) (integrable_const b) (by filter_upwards [hXb i] with ω h using h.2)
    rw [condExp_const (ℱ.le i)] at hlo hhi
    filter_upwards [hlo, hhi] with ω h1 h2 using ⟨h1, h2⟩
  set M : ℕ → Ω → ℝ := fun n ω => Real.exp (l * (∑ i ∈ Finset.range n, (X i ω - (μ[X i | ℱ i]) ω))
      - ψ * (∑ i ∈ Finset.range n, (X i ω - P i ω) ^ 2)) with hM
  set Z : ℕ → Ω → ℝ := fun n ω =>
    Real.exp (l * (X n ω - (μ[X n | ℱ n]) ω) - ψ * (X n ω - P n ω) ^ 2) with hZ
  have hsucc : ∀ n, M (n + 1) = M n * Z n := by
    intro n
    funext ω
    simp only [hM, hZ, Pi.mul_apply, Finset.sum_range_succ, ← Real.exp_add]
    congr 1
    ring
  have hMad : StronglyAdapted ℱ M := by
    intro n
    have hs1 : StronglyMeasurable[ℱ n]
        (fun ω => ∑ i ∈ Finset.range n, (X i ω - (μ[X i | ℱ i]) ω)) := by
      refine Finset.stronglyMeasurable_fun_sum _ (fun i hi => ?_)
      have hin : i + 1 ≤ n := by
        have := Finset.mem_range.1 hi
        omega
      exact ((hX i).mono (ℱ.mono hin)).sub ((hCm i).mono (ℱ.mono (by omega)))
    have hs2 : StronglyMeasurable[ℱ n]
        (fun ω => ∑ i ∈ Finset.range n, (X i ω - P i ω) ^ 2) := by
      refine Finset.stronglyMeasurable_fun_sum _ (fun i hi => ?_)
      have hin : i + 1 ≤ n := by
        have := Finset.mem_range.1 hi
        omega
      exact (((hX i).mono (ℱ.mono hin)).sub ((hP i).mono (ℱ.mono (by omega)))).pow 2
    exact Real.continuous_exp.comp_stronglyMeasurable ((hs1.const_mul l).sub (hs2.const_mul ψ))
  have hZm : ∀ n, StronglyMeasurable (Z n) := fun n =>
    Real.continuous_exp.comp_stronglyMeasurable
      ((((hXm n).sub ((hCm n).mono (ℱ.le n))).const_mul l).sub
        ((((hXm n).sub (hPm n)).pow 2).const_mul ψ))
  have hZb : ∀ n, ∀ᵐ ω ∂μ, ‖Z n ω‖ ≤ Real.exp (|l| * (b - a) + |ψ| * (b - a) ^ 2) := by
    intro n
    filter_upwards [hXb n, hPb n, hCb n] with ω hx hp hc
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_exp.2 (ebp_step_arg_le hx hc hp)
  have hZi : ∀ n, Integrable (Z n) μ := fun n =>
    Integrable.of_bound (hZm n).aestronglyMeasurable _ (hZb n)
  have hMi : ∀ n, Integrable (M n) μ := by
    intro n
    induction n with
    | zero =>
      have h0 : M 0 = fun _ => 1 := by
        funext ω
        simp [hM]
      rw [h0]
      exact integrable_const 1
    | succ n ih =>
      rw [hsucc n]
      exact ih.mul_bdd (hZm n).aestronglyMeasurable (hZb n)
  refine supermartingale_nat hMad hMi (fun n => ?_)
  set E : Ω → ℝ := fun ω => Real.exp (l * (P n ω - (μ[X n | ℱ n]) ω)) with hE
  set L : Ω → ℝ := fun ω => 1 + l * (X n ω - P n ω) with hL
  have hEm : StronglyMeasurable[ℱ n] E :=
    Real.continuous_exp.comp_stronglyMeasurable (((hP n).sub (hCm n)).const_mul l)
  have hEb : ∀ᵐ ω ∂μ, ‖E ω‖ ≤ Real.exp (|l| * (b - a)) := by
    filter_upwards [hPb n, hCb n] with ω hp hc
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_exp.2 (ebp_mul_sub_le hp hc)
  have hLi : Integrable L μ := (integrable_const 1).add (((hXi n).sub (hPi n)).const_mul l)
  have hDi : Integrable (E * L) μ := hLi.bdd_mul (hEm.mono (ℱ.le n)).aestronglyMeasurable hEb
  have h1 : μ[M (n + 1) | ℱ n] =ᵐ[μ] M n * μ[Z n | ℱ n] := by
    rw [hsucc n]
    exact condExp_mul_of_stronglyMeasurable_left (hMad n) (by rw [← hsucc n]; exact hMi (n + 1))
      (hZi n)
  have h2 : μ[Z n | ℱ n] ≤ᵐ[μ] μ[E * L | ℱ n] := by
    refine condExp_mono (hZi n) hDi ?_
    filter_upwards [hXb n, hPb n] with ω hx hp
    exact ebp_exp_step_le hfac hx.1 hp.2
  have h3 : μ[E * L | ℱ n] =ᵐ[μ] E * μ[L | ℱ n] :=
    condExp_mul_of_stronglyMeasurable_left hEm hDi hLi
  have h4 : μ[L | ℱ n] =ᵐ[μ] fun ω => 1 + l * ((μ[X n | ℱ n]) ω - P n ω) := by
    have hG : StronglyMeasurable[ℱ n] (fun ω => 1 - l * P n ω) :=
      stronglyMeasurable_const.sub ((hP n).const_mul l)
    have hGi : Integrable (fun ω => 1 - l * P n ω) μ :=
      (integrable_const 1).sub ((hPi n).const_mul l)
    have hsplit : L = (fun ω => 1 - l * P n ω) + l • X n := by
      funext ω
      simp only [hL, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hsplit]
    filter_upwards [condExp_add hGi ((hXi n).smul l) (ℱ n), condExp_smul l (X n) (ℱ n)]
      with ω e1 e2
    rw [e1, Pi.add_apply, e2, condExp_of_stronglyMeasurable (ℱ.le n) hG hGi, Pi.smul_apply,
      smul_eq_mul]
    ring
  have hMn : ∀ ω, 0 ≤ M n ω := fun ω => Real.exp_nonneg _
  filter_upwards [h1, h2, h3, h4] with ω e1 e2 e3 e4
  rw [e1, Pi.mul_apply]
  calc M n ω * μ[Z n | ℱ n] ω
      ≤ M n ω * μ[E * L | ℱ n] ω := mul_le_mul_of_nonneg_left e2 (hMn ω)
    _ = M n ω * (E ω * (1 + l * ((μ[X n | ℱ n]) ω - P n ω))) := by
        rw [e3, Pi.mul_apply, e4]
    _ ≤ M n ω * 1 :=
        mul_le_mul_of_nonneg_left (ebp_exp_mul_one_add_le_one l _ _) (hMn ω)
    _ = M n ω := mul_one _

/-- **Empirical-Bernstein supermartingale.** Let $\mu$ be a probability measure with a filtration
$(\mathcal{F}_n)_{n \ge 0}$, let $a < b$, and let $\lambda > 0$ with $(b - a)\lambda < 1$. Let
$(X_i)_{i \ge 0}$ and $(\hat X_i)_{i \ge 0}$ be real random variables such that each $X_i$ is
$\mathcal{F}_{i+1}$-measurable, each $\hat X_i$ is $\mathcal{F}_i$-measurable, and
$X_i \in [a, b]$ and $\hat X_i \in [a, b]$ almost surely. Write $c = b - a$,
$\psi = (-\log(1 - c\lambda) - c\lambda)/c^2$,
$S_n = \sum_{i < n} (X_i - \mathbb{E}[X_i \mid \mathcal{F}_i])$ and
$V_n = \sum_{i < n} (X_i - \hat X_i)^2$. Then the process $M_n = \exp(\lambda S_n - \psi V_n)$
is a supermartingale for $(\mathcal{F}_n)$ under $\mu$: each $M_n$ is
$\mathcal{F}_n$-measurable and integrable, and $\mathbb{E}[M_k \mid \mathcal{F}_n] \le M_n$
almost surely whenever $n \le k$.

Source: S. R. Howard, A. Ramdas, J. McAuliffe and J. Sekhon, *Time-uniform, nonparametric,
nonasymptotic confidence sequences*, Ann. Statist. 49(2), 1055–1080 (2021),
DOI 10.1214/20-AOS1991. [arXiv:1810.08240v9](https://arxiv.org/pdf/1810.08240v9),
Appendix A.8,
proof of Theorem 4, displays (89) and (90) (states the supermartingale property for
$[a, b] = [0, 1]$ and $\lambda \in [0, 1)$, taking that interval without loss of generality). -/
theorem empiricalBernstein_supermartingale {a b l : ℝ} (hab : a < b) (hl : 0 < l)
    (hlc : (b - a) * l < 1)
    (hX : ∀ i, StronglyMeasurable[ℱ (i + 1)] (X i)) (hP : ∀ i, StronglyMeasurable[ℱ i] (P i))
    (hXb : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc a b) (hPb : ∀ i, ∀ᵐ ω ∂μ, P i ω ∈ Set.Icc a b) :
    Supermartingale (fun n ω => Real.exp (l * (∑ i ∈ Finset.range n, (X i ω - (μ[X i | ℱ i]) ω))
      - empiricalBernsteinPsi (b - a) l * (∑ i ∈ Finset.range n, (X i ω - P i ω) ^ 2))) ℱ μ :=
  empiricalBernstein_supermartingale_of_factor μ
    (fun _ hx => empiricalBernstein_factor_le (sub_pos.2 hab) hl hlc hx) hX hP hXb hPb

end MathlibExt.Probability.Statistics

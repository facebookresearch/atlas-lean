/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.ProbabilityGeneratingFunction
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Probability.Distributions.Poisson.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Data.Nat.Factorial.Cast
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Volz equations for SIR epidemics on random networks

`volz_equations` proves the generating function derivative formulas, incidence and final-size
identities, disease-free threshold, Poisson specialization, and equal-mean comparison.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace WantedExt.Biology.VolzEquationsWanted

/-- The series `g_j(x) = ∑_k k (k - 1) ⋯ (k - j + 1) x^(k - j) p_k`, written as the integral of
`k.descFactorial j * x ^ (k - j)` against the degree law `ν`, with `p_k = ν {k}`. Terms with `k < j`
vanish, an integral that does not converge is read as `0`, and the definition accepts any measure
`ν` on `ℕ` and every real `x`. At `x = 1` it is the `j`-th factorial moment of `ν`. -/
noncomputable def factorialPgf (ν : Measure ℕ) (j : ℕ) (x : ℝ) : ℝ :=
  ∫ k, (k.descFactorial j : ℝ) * x ^ (k - j) ∂ν

/-- The infectious-edge component of Volz's vector field,
`r p_S p_I θ g₂(θ) / g₁(θ) - r p_I (1 - p_I) - μ p_I`, where `g_j` is `factorialPgf ν j`, `r` is the
transmission rate, `μ` the recovery rate, `θ` the probability of no transmission along an edge, and
`p_S`, `p_I` the conditional neighbor probabilities at a susceptible endpoint; division by zero is
read as `0`, and the expression is defined for every real argument. Volz (2008), as Miller (2011,
Section 3.1) restates it, has `dp_I/dt = r p_S p_I θ g″(θ) / g′(θ) - r p_I (1 - p_I) - μ p_I` for
probabilities `θ ∈ (0, 1]`. -/
noncomputable def infectiousRhs (ν : Measure ℕ) (r μ θ pS pI : ℝ) : ℝ :=
  r * pS * pI * θ * (factorialPgf ν 2 θ / factorialPgf ν 1 θ) -
    r * pI * (1 - pI) - μ * pI

/-- Solutions of Volz's equations on `t ≥ 0`: for every `t ≥ 0`, `θ(t) ∈ (0, 1]`;
`p_I(t), p_S(t) ∈ [0, 1]` with `p_I + p_S ≤ 1`; `S(t), I(t) ∈ [0, 1]` with `S + I ≤ 1`;
`S(t) = g(θ(t))`, where `g(x) = ∑_k p_k x^k` is the generating function of `ν`; and, with right
derivatives at `t = 0`, `θ' = -r p_I θ`, `p_I' = infectiousRhs ν r μ θ p_S p_I`,
`p_S' = r p_S p_I (1 - θ g₂(θ) / g₁(θ))` and `I' = r p_I θ g₁(θ) - μ I`, where `g_j` is
`factorialPgf ν j` and division by zero is read as `0`. A positive mean degree, which keeps `g₁(θ)`
positive, is a hypothesis of `volz_equations`, not part of this predicate. Volz (2008), as Miller
(2011, Section 3.1) restates it, states the system for probabilities `θ ∈ (0, 1]`. -/
structure IsSolution (ν : Measure ℕ) (r μ : ℝ) (θ pI pS S I : ℝ → ℝ) : Prop where
  /-- The probability of no transmission along an edge is positive at finite time. -/
  theta_mem : ∀ t, 0 ≤ t → θ t ∈ Ioc 0 1
  /-- The conditional neighbor probabilities form part of a probability vector. -/
  edge_probabilities : ∀ t, 0 ≤ t →
    pI t ∈ Icc 0 1 ∧ pS t ∈ Icc 0 1 ∧ pI t + pS t ≤ 1
  /-- Susceptible and infectious fractions form part of a normalized population vector. -/
  population_fractions : ∀ t, 0 ≤ t →
    S t ∈ Icc 0 1 ∧ I t ∈ Icc 0 1 ∧ S t + I t ≤ 1
  /-- Susceptibility is the degree average of `θ t ^ k`. -/
  susceptible_eq : ∀ t, 0 ≤ t → S t = MathlibExt.Probability.pgf id ν (θ t)
  /-- The first Volz equation, with a right derivative at zero. -/
  theta_deriv : ∀ t, 0 ≤ t →
    HasDerivWithinAt θ (-r * pI t * θ t) (Ici 0) t
  /-- The second Volz equation. -/
  infectious_edge_deriv : ∀ t, 0 ≤ t →
    HasDerivWithinAt pI (infectiousRhs ν r μ (θ t) (pS t) (pI t)) (Ici 0) t
  /-- The third Volz equation. -/
  susceptible_edge_deriv : ∀ t, 0 ≤ t →
    HasDerivWithinAt pS
      (r * pS t * pI t * (1 - θ t * factorialPgf ν 2 (θ t) /
        factorialPgf ν 1 (θ t))) (Ici 0) t
  /-- Infectious individuals arise through incidence and recover at rate `μ`. -/
  infectious_deriv : ∀ t, 0 ≤ t →
    HasDerivWithinAt I
      (r * pI t * θ t * factorialPgf ν 1 (θ t) - μ * I t) (Ici 0) t

private lemma factorialTerm_hasDerivAt (k j : ℕ) (x : ℝ) :
    HasDerivAt (fun y => (k.descFactorial j : ℝ) * y ^ (k - j))
      ((k.descFactorial (j + 1) : ℝ) * x ^ (k - (j + 1))) x := by
  simpa only [Nat.descFactorial_succ, Nat.cast_mul, Nat.sub_sub, mul_assoc, mul_left_comm] using
    (hasDerivAt_pow (k - j) x).const_mul (k.descFactorial j : ℝ)

private lemma norm_factorialTerm_le (k j : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ‖(k.descFactorial j : ℝ) * x ^ (k - j)‖ ≤ (k.descFactorial j : ℝ) := by
  have hx' : |x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), norm_pow, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) (pow_le_one₀ (abs_nonneg x) hx')

private lemma integrable_factorialTerm {ν : Measure ℕ} {j : ℕ}
    (hj : Integrable (fun k : ℕ => (k.descFactorial j : ℝ)) ν)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    Integrable (fun k : ℕ => (k.descFactorial j : ℝ) * x ^ (k - j)) ν :=
  hj.mono' (measurable_from_nat.aestronglyMeasurable) <|
    ae_of_all _ fun k => norm_factorialTerm_le k j hx

private lemma factorialPgf_hasDerivWithinAt {ν : Measure ℕ} {j : ℕ}
    (hj : Integrable (fun k : ℕ => (k.descFactorial j : ℝ)) ν)
    (hj' : Integrable (fun k : ℕ => (k.descFactorial (j + 1) : ℝ)) ν)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (factorialPgf ν j) (factorialPgf ν (j + 1) x) (Icc 0 1) x := by
  let f (k : ℕ) (y : ℝ) := (k.descFactorial j : ℝ) * y ^ (k - j)
  have hmem : ∀ᶠ y in 𝓝[Icc (0 : ℝ) 1 \ {x}] x, y ∈ Icc (0 : ℝ) 1 \ {x} :=
    self_mem_nhdsWithin
  have hbound (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1 \ {x}) (k : ℕ) :
      ‖slope (f k) x y‖ ≤ (k.descFactorial (j + 1) : ℝ) := by
    have hne : y ≠ x := by simpa only [mem_singleton_iff] using hy.2
    rw [slope_def_field, norm_div, div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hne))]
    exact (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z _ => (factorialTerm_hasDerivAt k j z).hasDerivWithinAt)
      (fun z hz => norm_factorialTerm_le k (j + 1) hz) hx hy.1
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hlimit := tendsto_integral_filter_of_dominated_convergence
    (F := fun y k => slope (f k) x y)
    (fun k : ℕ => (k.descFactorial (j + 1) : ℝ))
    (Eventually.of_forall fun _ => measurable_from_nat.aestronglyMeasurable)
    (hmem.mono fun y hy => ae_of_all _ (hbound y hy)) hj'
    (ae_of_all _ fun k => hasDerivWithinAt_iff_tendsto_slope.mp
      (factorialTerm_hasDerivAt k j x).hasDerivWithinAt)
  refine hlimit.congr' (hmem.mono fun y hy => ?_)
  simp only [factorialPgf, slope_def_field, div_eq_inv_mul, f]
  rw [integral_const_mul,
    integral_sub (integrable_factorialTerm hj hy.1) (integrable_factorialTerm hj hx)]

private lemma factorialPgf_zero (ν : Measure ℕ) :
    factorialPgf ν 0 = MathlibExt.Probability.pgf id ν := by
  funext x
  simp [factorialPgf, MathlibExt.Probability.pgf]

private lemma factorialPgf_one_pos {ν : Measure ℕ}
    (hmean : Integrable (fun k : ℕ => (k.descFactorial 1 : ℝ)) ν)
    (hpos : 0 < factorialPgf ν 1 1) {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    0 < factorialPgf ν 1 x := by
  have hsupport : Function.support (fun k : ℕ => (k.descFactorial 1 : ℝ) * x ^ (k - 1)) =
      Function.support (fun k : ℕ => (k.descFactorial 1 : ℝ)) := by
    ext k
    simp [Function.mem_support, pow_ne_zero _ hx.1.ne']
  rw [factorialPgf] at hpos ⊢
  simp only [one_pow, mul_one] at hpos
  rw [integral_pos_iff_support_of_nonneg
    (f := fun k : ℕ => (k.descFactorial 1 : ℝ))
    (fun k => Nat.cast_nonneg (k.descFactorial 1)) hmean] at hpos
  rwa [integral_pos_iff_support_of_nonneg
    (f := fun k : ℕ => (k.descFactorial 1 : ℝ) * x ^ (k - 1))
    (fun k => mul_nonneg (Nat.cast_nonneg (k.descFactorial 1)) (pow_nonneg hx.1.le _))
    (integrable_factorialTerm hmean ⟨hx.1.le, hx.2⟩), hsupport]

private lemma antitoneOn_of_hasDerivWithinAt_nonpos {f d : ℝ → ℝ}
    (hf : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt f (d t) (Ici 0) t)
    (hd : ∀ t ∈ Ici (0 : ℝ), d t ≤ 0) : AntitoneOn f (Ici 0) := by
  have hderiv : ∀ t ∈ interior (Ici (0 : ℝ)), HasDerivAt f (d t) t := fun t ht =>
    (hf t (interior_subset ht)).hasDerivAt (mem_interior_iff_mem_nhds.mp ht)
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
    (fun t ht => (hf t ht).continuousWithinAt)
    (fun t ht => (hderiv t ht).differentiableAt.differentiableWithinAt) fun t ht => ?_
  rw [(hderiv t ht).deriv]
  exact hd t (interior_subset ht)

private lemma factorialPgf_poisson (lambda : ℝ≥0) (j : ℕ) (x : ℝ) :
    factorialPgf (poissonMeasure lambda) j x = (lambda : ℝ) ^ j *
      Real.exp ((lambda : ℝ) * (x - 1)) := by
  let term (n : ℕ) := Real.exp (-(lambda : ℝ)) * (lambda : ℝ) ^ n / (n.factorial : ℝ) *
    ((n.descFactorial j : ℝ) * x ^ (n - j))
  let c := Real.exp (-(lambda : ℝ)) * (lambda : ℝ) ^ j
  have hterm (n : ℕ) : term (n + j) = c * (((lambda : ℝ) * x) ^ n / (n.factorial : ℝ)) := by
    have hfact := congrArg (fun k : ℕ => (k : ℝ))
      (Nat.factorial_mul_descFactorial (Nat.le_add_left j n))
    rw [Nat.add_sub_cancel, Nat.cast_mul] at hfact
    have hcancel : ((n + j).descFactorial j : ℝ) / ((n + j).factorial : ℝ) =
        1 / (n.factorial : ℝ) := by
      field_simp
      simpa only [mul_comm] using hfact
    calc
      term (n + j) = c * (((lambda : ℝ) * x) ^ n) *
          (((n + j).descFactorial j : ℝ) / ((n + j).factorial : ℝ)) := by
        simp only [term, c, Nat.add_sub_cancel, pow_add, mul_pow]
        ring
      _ = _ := by rw [hcancel]; ring
  have hsum : HasSum (fun n => term (n + j)) (c * Real.exp ((lambda : ℝ) * x)) := by
    simp only [hterm, Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp ((lambda : ℝ) * x)).mul_left c
  have hzero : ∑ n ∈ Finset.range j, term n = 0 := by
    refine Finset.sum_eq_zero fun n hn => ?_
    simp [term, Nat.descFactorial_of_lt (Finset.mem_range.mp hn)]
  rw [factorialPgf, integral_poissonMeasure]
  change ∑' n, term n = _
  rw [← hsum.summable.sum_add_tsum_nat_add', hzero, zero_add, hsum.tsum_eq]
  rw [show (lambda : ℝ) * (x - 1) = -(lambda : ℝ) + (lambda : ℝ) * x by ring,
    Real.exp_add]
  dsimp [c]
  ring

/-- Volz's deterministic large-population configuration-model SIR equations and consequences.
The probability measure `ν` is the normalized nonnegative degree law, with
`p_k = ν.real {k}` and `g = MathlibExt.Probability.pgf id ν`. Finite first and second
factorial moments give `g′` and `g″` as `factorialPgf ν 1` and `factorialPgf ν 2` within
`[0, 1]`, including one-sided endpoint derivatives. The mean is positive; solutions use
positive no-transmission probabilities at finite times, so the conditional denominators
are nonzero. The definition `IsSolution` states all three Volz equations, `S = g ∘ θ`,
the infectious-fraction equation, and probability-vector constraints.

For such trajectories, `θ` and `S` are non-increasing and minus the susceptible derivative
is the incidence. The derivative of the infectious component at `(θ, pS, pI) = (1, 1, 0)`
with respect to `pI` is `(r + μ) * (R₀ - 1)`, where `R₀` is per-edge transmissibility
`r / (r + μ)` times the mean excess degree. A limiting `θLimit` gives the ever-infected
population fraction `1 - g θLimit` (including infections present initially).
For Poisson degrees the PGF is exponential, the derivative ratio is `λ * θ`, and
`R₀ = λ * r / (r + μ)`. The phrase “heavier-tailed at the same mean” is interpreted
precisely as a strictly larger second factorial moment at equal positive mean.
No stochastic convergence or existence of the deterministic trajectories is asserted.

Sources: E. Volz, “SIR dynamics in random networks with heterogeneous connectivity”,
Journal of Mathematical Biology 56 (2008), 293–310,
https://doi.org/10.1007/s00285-007-0116-4;
J. C. Miller, “A note on a paper by Erik Volz: SIR dynamics in random networks”,
Journal of Mathematical Biology 62 (2011), 349–358,
https://doi.org/10.1007/s00285-010-0337-9. -/
public theorem volz_equations
    (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hmean : Integrable (fun k : ℕ => (k : ℝ)) ν)
    (hsecond : Integrable (fun k : ℕ => (k.descFactorial 2 : ℝ)) ν)
    (hmean_pos : 0 < factorialPgf ν 1 1)
    (r μ : ℝ) (hr : 0 < r) (hμ : 0 < μ) :
    let g := MathlibExt.Probability.pgf id ν
    let g₁ := factorialPgf ν 1
    let g₂ := factorialPgf ν 2
    let R₀ := r / (r + μ) * (g₂ 1 / g₁ 1)
    (∀ x ∈ Icc (0 : ℝ) 1,
      g x = ∑' k : ℕ, ν.real {k} * x ^ k ∧
      HasDerivWithinAt g (g₁ x) (Icc 0 1) x ∧
      HasDerivWithinAt g₁ (g₂ x) (Icc 0 1) x) ∧
    g₁ 1 = ∑' k : ℕ, (k : ℝ) * ν.real {k} ∧
    g₂ 1 = ∑' k : ℕ, (k : ℝ) * ((k : ℝ) - 1) * ν.real {k} ∧
    (∀ x ∈ Ioc (0 : ℝ) 1, 0 < g₁ x) ∧
    R₀ = r / (r + μ) *
      ((∑' k : ℕ, (k : ℝ) * ((k : ℝ) - 1) * ν.real {k}) /
        (∑' k : ℕ, (k : ℝ) * ν.real {k})) ∧
    (r * g₂ 1 / g₁ 1 - r - μ = (r + μ) * (R₀ - 1)) ∧
    HasDerivAt (infectiousRhs ν r μ 1 1) ((r + μ) * (R₀ - 1)) 0 ∧
    ((0 < (r + μ) * (R₀ - 1)) ↔ 1 < R₀) ∧
    (∀ θ pI pS S I : ℝ → ℝ, IsSolution ν r μ θ pI pS S I →
      AntitoneOn θ (Ici 0) ∧ AntitoneOn S (Ici 0) ∧
      (∀ t, 0 ≤ t →
        HasDerivWithinAt S (-r * pI t * θ t * g₁ (θ t)) (Ici 0) t) ∧
      (∀ θLimit ∈ Icc (0 : ℝ) 1, Tendsto θ atTop (𝓝 θLimit) →
        Tendsto (fun t => 1 - S t) atTop (𝓝 (1 - g θLimit)))) ∧
    (∀ lambda : ℝ≥0, 0 < lambda →
      (∀ x : ℝ,
        MathlibExt.Probability.pgf id (poissonMeasure lambda) x =
          Real.exp ((lambda : ℝ) * (x - 1)) ∧
        x * factorialPgf (poissonMeasure lambda) 2 x /
          factorialPgf (poissonMeasure lambda) 1 x = (lambda : ℝ) * x) ∧
      r / (r + μ) * (factorialPgf (poissonMeasure lambda) 2 1 /
        factorialPgf (poissonMeasure lambda) 1 1) = (lambda : ℝ) * r / (r + μ)) ∧
    (∀ ν' : Measure ℕ, IsProbabilityMeasure ν' →
      Integrable (fun k : ℕ => (k : ℝ)) ν' →
      Integrable (fun k : ℕ => (k.descFactorial 2 : ℝ)) ν' →
      factorialPgf ν' 1 1 = g₁ 1 → g₂ 1 < factorialPgf ν' 2 1 →
      R₀ < r / (r + μ) * (factorialPgf ν' 2 1 / factorialPgf ν' 1 1))
    := by
  dsimp only
  have hfirst : Integrable (fun k : ℕ => (k.descFactorial 1 : ℝ)) ν := by
    simpa only [Nat.descFactorial_one] using hmean
  have hzero : Integrable (fun k : ℕ => (k.descFactorial 0 : ℝ)) ν := by
    simpa only [Nat.descFactorial_zero, Nat.cast_one] using
      (integrable_const (1 : ℝ) : Integrable (fun _ : ℕ => (1 : ℝ)) ν)
  have hg (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt (MathlibExt.Probability.pgf id ν) (factorialPgf ν 1 x) (Icc 0 1) x := by
    rw [← factorialPgf_zero]
    exact factorialPgf_hasDerivWithinAt hzero hfirst hx
  have hpos (x : ℝ) (hx : x ∈ Ioc (0 : ℝ) 1) : 0 < factorialPgf ν 1 x :=
    factorialPgf_one_pos hfirst hmean_pos hx
  have hm₁ : factorialPgf ν 1 1 = ∑' k : ℕ, (k : ℝ) * ν.real {k} := by
    simpa only [factorialPgf, Nat.descFactorial_one, one_pow, mul_one, smul_eq_mul, mul_comm] using
      integral_countable hmean
  have hm₂ : factorialPgf ν 2 1 = ∑' k : ℕ, (k : ℝ) * ((k : ℝ) - 1) * ν.real {k} := by
    unfold factorialPgf
    simp only [one_pow, mul_one]
    rw [integral_countable hsecond]
    simp only [Nat.cast_descFactorial_two, smul_eq_mul]
    exact tsum_congr fun k => mul_comm _ _
  have hrate : 0 < r + μ := add_pos hr hμ
  have hgrowth : r * factorialPgf ν 2 1 / factorialPgf ν 1 1 - r - μ =
      (r + μ) * (r / (r + μ) * (factorialPgf ν 2 1 / factorialPgf ν 1 1) - 1) := by
    field_simp [hrate.ne', hmean_pos.ne']
    ring
  refine ⟨?_, hm₁, hm₂, hpos, by rw [hm₁, hm₂], hgrowth, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    refine ⟨?_, hg x hx, factorialPgf_hasDerivWithinAt hfirst hsecond hx⟩
    rw [MathlibExt.Probability.pgf_eq_tsum id ν measurable_id
      (abs_le.mpr ⟨by linarith [hx.1], hx.2⟩)]
    exact tsum_congr fun _ => mul_comm _ _
  · rw [← hgrowth]
    have hId := hasDerivAt_id (0 : ℝ)
    have h :=
      (((hId.const_mul (r * 1 * 1)).mul_const (factorialPgf ν 2 1 / factorialPgf ν 1 1)).sub
        ((hId.const_mul r).mul (hId.const_sub 1))).sub (hId.const_mul μ)
    convert h using 1
    · funext p
      simp [infectiousRhs]
    · simp
      ring
  · rw [mul_pos_iff_of_pos_left hrate, sub_pos]
  · intro θ pI pS S I h
    have hθ : MapsTo θ (Ici (0 : ℝ)) (Icc (0 : ℝ) 1) := fun t ht =>
      ⟨(h.theta_mem t ht).1.le, (h.theta_mem t ht).2⟩
    have hS (t : ℝ) (ht : 0 ≤ t) :
        HasDerivWithinAt S (-r * pI t * θ t * factorialPgf ν 1 (θ t)) (Ici 0) t := by
      rw [mul_comm (-r * pI t * θ t)]
      exact ((hg (θ t) (hθ ht)).comp t (h.theta_deriv t ht) hθ).congr
        (fun y hy => h.susceptible_eq y hy) (h.susceptible_eq t ht)
    have hθsign (t : ℝ) (ht : 0 ≤ t) : -r * pI t * θ t ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le) (h.edge_probabilities t ht).1.1)
        (h.theta_mem t ht).1.le
    refine ⟨antitoneOn_of_hasDerivWithinAt_nonpos h.theta_deriv hθsign,
      antitoneOn_of_hasDerivWithinAt_nonpos hS
        (fun t ht => mul_nonpos_of_nonpos_of_nonneg (hθsign t ht) (hpos _ (h.theta_mem t ht)).le),
      hS, ?_⟩
    intro θLimit hl hlim
    have hwithin := tendsto_nhdsWithin_iff.mpr
      ⟨hlim, (eventually_ge_atTop (0 : ℝ)).mono fun _ ht => hθ ht⟩
    have hpgf := (hg θLimit hl).continuousWithinAt.tendsto.comp hwithin
    exact (tendsto_const_nhds.sub hpgf).congr' <|
      (eventually_ge_atTop (0 : ℝ)).mono fun t ht => by simp [Function.comp, h.susceptible_eq t ht]
  · intro lambda hl
    have hl' : 0 < (lambda : ℝ) := by exact_mod_cast hl
    have hratio (x : ℝ) : factorialPgf (poissonMeasure lambda) 2 x /
        factorialPgf (poissonMeasure lambda) 1 x = (lambda : ℝ) := by
      rw [factorialPgf_poisson, factorialPgf_poisson, pow_one, pow_two]
      field_simp [hl'.ne', (Real.exp_pos _).ne']
    refine ⟨fun x => ⟨?_, ?_⟩, ?_⟩
    · rw [← factorialPgf_zero, factorialPgf_poisson, pow_zero, one_mul]
    · rw [mul_div_assoc, hratio, mul_comm]
    · rw [hratio]
      ring
  · intro ν' _ _ _ heq hlt
    rw [heq]
    exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hlt hmean_pos) (div_pos hr hrate)

end WantedExt.Biology.VolzEquationsWanted

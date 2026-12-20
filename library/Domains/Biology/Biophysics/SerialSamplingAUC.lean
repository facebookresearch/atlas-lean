/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic

/-!
# The serial-sampling estimator of the area to infinity

This file constructs `serialSamplingAUC`, the serial-sampling estimator of the area under the mean
concentration curve to infinity: the estimated terminal rate, the sample estimate, absent where the
rate vanishes, and the population area, present when the terminal log measurements are integrable
and the population rate is positive.

The estimated rate is independent of the vector of early sample means because the two are
functions of disjoint groups of the jointly independent measurements. The tail term of the
population area is the integral of `μ_K * exp (-λ * (s - t_K))` over `s > t_K`.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory

namespace WantedExt.Biology.Biophysics.SerialSamplingAUC

/-- **Serial-sampling estimator of the area under the mean concentration curve to infinity.**
On a probability space with measure `P`, sampling times are strictly increasing, starting at zero.
The indices in `Fin J` are zero-based: `K` is the last early index, with at least two early and
at least two terminal times. The group at time `t j` has `n j ≥ 1` positive concentration
measurements, one per subject. The pairs $(j,i)$ are
all distinct subjects with jointly independent measurements; within one group the measurements
have the same law and finite variance. Write $\mu_j$ for their common expectation and $\bar x_j$
for their arithmetic mean. Write $w_j$ for the early trapezoidal weights: half the adjacent time
gap at either endpoint and half the gap between the next and previous times in the interior.

Given deterministic shifts $c_j$, let $y_{ij}=\log x_{ij}+c_j$ on the terminal groups, and let
$\bar y_j$ be their arithmetic means. For terminal indices put $a_j=t_j-\bar t$, where $\bar t$ is
the terminal time mean, and $u_j=a_j/\sum_{l>K}a_l^2$. The construction specifies three outputs:

* The terminal rate is $\hat\lambda=-\sum_{j>K}u_j\bar y_j$ (minus the least-squares slope).
  It is independent of the vector of early sample means, which uses disjoint subject groups.
* The sample estimate is absent where $\hat\lambda=0$. Otherwise it is both
  $\sum_{j\le K} w_j\bar x_j+\bar x_K/\hat\lambda$ and
  $\sum_{j<K} w_j\bar x_j+\bar x_K(w_K+1/\hat\lambda)$. The two terms in the first
  expression both use the mean at $K$; their independence is not assumed.
* When the terminal $y_{ij}$ are integrable and $\lambda=-\sum_{j>K}u_j\mathbb E[y_{ij}]>0$,
  the population area is the mean-curve trapezoidal sum $\sum_{j\le K}w_j\mu_j$ plus
  $\mu_K/\lambda$, the integral on $(t_K,\infty)$ of $\mu_K\exp(-\lambda(s-t_K))$ in $s$.
  The population output is absent otherwise. Common expectations are represented by the
  expectations of the first subject in each nonempty group.

The index bounds `_hK` and `_hTerminal`, the time conditions `_hZero` and `_hTimes`, the
positivity `_hPos` and the common law `_hSameLaw` state the page's design; the construction
does not use them. It uses the finite variance `hVariance` only for the measurability of the
measurements.

Source: M. J. Wolfsegger and T. Jaki, *Estimation of AUC from 0 to Infinity in Serial Sacrifice
Designs*, J. Pharmacokinet. Pharmacodyn. 32 (2005), 757–766,
https://doi.org/10.1007/s10928-005-0044-0; authors' manuscript at
https://eprints.lancs.ac.uk/id/eprint/740/1/AUC.pdf, “Area Estimation” and “Elimination Rate”,
equations (1)–(7) and (10). The page's formulation uses arbitrary deterministic shifts instead of
the specific shift in (5) and omits the separate bias correction (15) from (3). The source does
not prove that $\hat\lambda$ is independent of the vector of early means; it states the
independence only for the trapezoidal sum $\sum_{j\le K}w_j\bar x_j$ (“Area Estimation”). The
source does not prove the tail-integral identity. Its theoretical area (1) uses
$\mu_{\hat\lambda}=-\sum_{j>K}u_j\ln\mu_j$ from (10); the population output here uses
$\lambda=-\sum_{j>K}u_j\mathbb E[y_{ij}]$ instead, as the page does. -/
def serialSamplingAUC {Ω : Type*} [MeasurableSpace Ω] {J : ℕ}
    (K : Fin J) (_hK : 0 < K.val) (_hTerminal : K.val + 2 < J)
    (t : Fin J → ℝ) (_hZero : t ⟨0, Nat.zero_lt_of_lt K.isLt⟩ = 0)
    (_hTimes : StrictMono t) (n : Fin J → ℕ) (hn : ∀ j, 0 < n j) (P : Measure Ω)
    (X : (j : Fin J) → Fin (n j) → Ω → ℝ) (c : Fin J → ℝ)
    (_hPos : ∀ j i ω, 0 < X j i ω) (hVariance : ∀ j i, MemLp (X j i) 2 P)
    (_hSameLaw : ∀ j i i', IdentDistrib (X j i) (X j i') P P)
    (hIndependent : iIndepFun (fun p : Sigma (fun j : Fin J => Fin (n j)) => X p.1 p.2) P) :
    let early := Finset.univ.filter fun j : Fin J => j ≤ K
    let beforeK := Finset.univ.filter fun j : Fin J => j < K
    let terminal := Finset.univ.filter fun j : Fin J => K < j
    let prev (j : Fin J) := t ⟨j.val - 1, (Nat.sub_le _ _).trans_lt j.isLt⟩
    let w (j : Fin J) :=
      if h : j.val < K.val then
        let next := t ⟨j.val + 1, by have := K.isLt; omega⟩
        (next - if j.val = 0 then t j else prev j) / 2
      else if j = K then (t K - prev K) / 2 else 0
    let xBar (j : Fin J) (ω : Ω) := (∑ i, X j i ω) / (n j : ℝ)
    let y (j : Fin J) (i : Fin (n j)) (ω : Ω) := Real.log (X j i ω) + c j
    let yBar (j : Fin J) (ω : Ω) := (∑ i, y j i ω) / (n j : ℝ)
    let tBar := (∑ j ∈ terminal, t j) / (terminal.card : ℝ)
    let a (j : Fin J) := t j - tBar
    let u (j : Fin J) := a j / (∑ l ∈ terminal, (a l) ^ 2)
    let lambdaHat (ω : Ω) := -(∑ j ∈ terminal, u j * yBar j ω)
    let μ (j : Fin J) := ∫ ω, X j ⟨0, hn j⟩ ω ∂P
    let lambdaPop := -(∑ j ∈ terminal, u j * (∫ ω, y j ⟨0, hn j⟩ ω ∂P))
    let hasPopulation := (∀ j ∈ terminal, ∀ i, Integrable (y j i) P) ∧ 0 < lambdaPop
    { result : (Ω → ℝ) × (Ω → Option ℝ) × Option ℝ //
      let (rate, estimate, population) := result
      rate = lambdaHat ∧
        IndepFun (fun ω (j : {j : Fin J // j ≤ K}) => xBar j.val ω) rate P ∧
        (∀ ω, rate ω = 0 → estimate ω = none) ∧
        (∀ ω, rate ω ≠ 0 →
          estimate ω = some ((∑ j ∈ early, w j * xBar j ω) + xBar K ω / rate ω) ∧
          estimate ω = some ((∑ j ∈ beforeK, w j * xBar j ω) +
            xBar K ω * (w K + 1 / rate ω))) ∧
        (hasPopulation →
          population = some ((∑ j ∈ early, w j * μ j) + μ K / lambdaPop) ∧
          μ K / lambdaPop = ∫ s in Set.Ioi (t K), μ K * Real.exp (-lambdaPop * (s - t K))) ∧
        (¬ hasPopulation → population = none) } := by
  intro early beforeK terminal prev w xBar y yBar tBar a u lambdaHat μ lambdaPop hasPopulation
  classical
  refine ⟨(lambdaHat,
    fun ω ↦ if lambdaHat ω = 0 then none
      else some ((∑ j ∈ early, w j * xBar j ω) + xBar K ω / lambdaHat ω),
    if hasPopulation then some ((∑ j ∈ early, w j * μ j) + μ K / lambdaPop) else none), ?_⟩
  refine ⟨rfl, ?_, fun ω h ↦ ite_eq_left h,
    fun ω h ↦ ⟨ite_eq_right h, (ite_eq_right h).trans (congrArg some ?_)⟩,
    fun h ↦ ⟨ite_eq_left h, ?_⟩, fun h ↦ ite_eq_right h⟩
  · -- The early means and the estimated rate use disjoint groups of the independent measurements.
    let S : Finset (Sigma fun j : Fin J => Fin (n j)) := Finset.univ.filter fun p ↦ p.1 ≤ K
    let T : Finset (Sigma fun j : Fin J => Fin (n j)) := Finset.univ.filter fun p ↦ K < p.1
    have hST : Disjoint S T := by
      rw [Finset.disjoint_filter]
      exact fun p _ h1 h2 ↦ absurd h2 (not_lt.2 h1)
    have hS : ∀ (j : {j : Fin J // j ≤ K}) (i : Fin (n j.1)),
        (⟨j.1, i⟩ : Sigma fun j : Fin J => Fin (n j)) ∈ S :=
      fun j i ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, j.2⟩
    have hT : ∀ (j : terminal) (i : Fin (n j.1)),
        (⟨j.1, i⟩ : Sigma fun j : Fin J => Fin (n j)) ∈ T :=
      fun j i ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 j.2).2⟩
    have h0 := hIndependent.indepFun_finset₀ S T hST fun p ↦
      (hVariance p.1 p.2).aestronglyMeasurable.aemeasurable
    have hφ : Measurable fun (g : S → ℝ) (j : {j : Fin J // j ≤ K}) ↦
        (∑ i : Fin (n j.1), g ⟨⟨j.1, i⟩, hS j i⟩) / (n j.1 : ℝ) :=
      Measurable.of_eval fun j ↦
        (Finset.measurable_sum (f := fun (i : Fin (n j.1)) (g : S → ℝ) ↦ g ⟨⟨j.1, i⟩, hS j i⟩)
          Finset.univ fun i _ ↦ measurable_pi_apply _).div_const _
    have hψ : Measurable fun g : T → ℝ ↦ -(∑ j ∈ terminal.attach, u j.1 *
        ((∑ i : Fin (n j.1), (Real.log (g ⟨⟨j.1, i⟩, hT j i⟩) + c j.1)) / (n j.1 : ℝ))) := by
      refine Measurable.neg (Finset.measurable_sum (f := fun (j : terminal) (g : T → ℝ) ↦ u j.1 *
        ((∑ i : Fin (n j.1), (Real.log (g ⟨⟨j.1, i⟩, hT j i⟩) + c j.1)) / (n j.1 : ℝ))) _
          fun j _ ↦ ?_)
      refine Measurable.const_mul (Measurable.div_const ?_ _) _
      exact Finset.measurable_sum (f := fun (i : Fin (n j.1)) (g : T → ℝ) ↦
        Real.log (g ⟨⟨j.1, i⟩, hT j i⟩) + c j.1) _ fun i _ ↦
          (Real.measurable_log.comp (measurable_pi_apply _)).add_const _
    refine (h0.comp hφ hψ).congr (ae_of_all _ fun ω ↦ rfl) (ae_of_all _ fun ω ↦ ?_)
    exact congrArg Neg.neg (Finset.sum_attach terminal fun j ↦ u j * yBar j ω)
  · -- The two forms of the sample estimate.
    have hE : early = insert K beforeK := by
      ext j
      simp only [early, beforeK, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      exact le_iff_eq_or_lt
    have hK : K ∉ beforeK := by simp [beforeK]
    rw [hE, Finset.sum_insert hK]
    ring
  · -- The tail term is the integral of the exponential tail beyond the last early time.
    have hl : 0 < lambdaPop := h.2
    have hfun : (fun s ↦ μ K * Real.exp (-lambdaPop * (s - t K))) =
        fun s ↦ μ K * Real.exp (lambdaPop * t K) * Real.exp (-lambdaPop * s) := by
      funext s
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    rw [hfun, integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.2 hl), neg_div_neg_eq,
      mul_div_assoc', mul_assoc, ← Real.exp_add,
      show lambdaPop * t K + -lambdaPop * t K = 0 by ring, Real.exp_zero, mul_one]

end WantedExt.Biology.Biophysics.SerialSamplingAUC

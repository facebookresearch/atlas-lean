/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
public import Mathlib.Analysis.Convex.Continuous

/-!
# Convex and concave functions of martingales

If `X` is a martingale and `φ : ℝ → ℝ` is convex with `E|φ(Xₙ)| < ∞` for
all `n`, then `φ ∘ X` is a submartingale. The proof is conditional Jensen's
inequality together with the martingale property `E[Xⱼ | ℱᵢ] = Xᵢ`. Two
companions follow the same proof: a convex nondecreasing `φ` sends a
submartingale to a submartingale, and a concave `φ` sends a martingale to a
supermartingale.

## Source

This formalizes the target "Claim" (Lecture 26 / Lecture 27, Martingale
observations) of `v1/Atlas/TheoryOfProbability/targets.yaml`: "If `Xₙ` is a
martingale w.r.t. `ℱₙ` and `φ` is convex with `E|φ(Xₙ)| < ∞` then `φ(Xₙ)`
is a submartingale", whose v1 formalization is
`v1/Atlas/TheoryOfProbability/code/ConvexSubmartingale.lean`
(`MeasureTheory.convex_comp_martingale_is_submartingale`). The statement is
ported unchanged (modulo namespacing/naming). The two companions are not in
v1; they are the same one-step conditional-Jensen argument.

## Main results

* `MeasureTheory.Martingale.submartingale_comp_convex`: a convex function
  of a martingale is a submartingale.
* `MeasureTheory.Submartingale.comp_convex_of_monotoneOn`: a convex
  nondecreasing function of a submartingale is a submartingale.
* `MeasureTheory.Martingale.supermartingale_comp_concave`: a concave
  function of a martingale is a supermartingale.
-/

@[expose] public section

open MeasureTheory Filter

namespace MeasureTheory

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}

/-- Let $(\mathcal{F}_n)_{n \in \mathbb{N}}$ be a filtration such that $\mu$ is σ-finite on every
σ-algebra $\mathcal{F}_n$, and let $(X_n)_{n \in \mathbb{N}}$ be a real-valued process that is
strongly adapted to $(\mathcal{F}_n)$ with every $X_n$ integrable. Let
$\varphi : \mathbb{R} \to \mathbb{R}$ be convex with every $\varphi(X_n)$ integrable, and suppose
$\varphi(X_i) \le \varphi(\mu[X_j \mid \mathcal{F}_i])$ almost everywhere for all $i \le j$. Then
$(\varphi(X_n))_{n \in \mathbb{N}}$ is a submartingale, by conditional Jensen's inequality. -/
private theorem submartingale_comp_convex_of_le_comp_condExp
    {ℱ : Filtration ℕ m0} {X : ℕ → Ω → ℝ} [SigmaFiniteFiltration μ ℱ]
    (hX_adp : StronglyAdapted ℱ X) (hX_int : ∀ n, Integrable (X n) μ)
    {φ : ℝ → ℝ} (hφ_convex : ConvexOn ℝ Set.univ φ)
    (hφ_int : ∀ n, Integrable (fun ω => φ (X n ω)) μ)
    (hstep : ∀ i j, i ≤ j → (fun ω => φ (X i ω)) ≤ᵐ[μ] (φ ∘ μ[X j | ℱ i])) :
    Submartingale (fun n ω => φ (X n ω)) ℱ μ := by
  have hφ_cont : Continuous φ :=
    continuousOn_univ.1 (hφ_convex.continuousOn isOpen_univ)
  refine ⟨?_, ?_, ?_⟩
  · intro n
    exact hφ_cont.comp_stronglyMeasurable (hX_adp n)
  · intro i j hij
    have hJensen : (φ ∘ μ[X j | ℱ i]) ≤ᵐ[μ] μ[φ ∘ X j | ℱ i] :=
      hφ_convex.map_condExp_le_of_finiteDimensional (ℱ.le i) (hX_int j) (hφ_int j)
    exact (hstep i j hij).trans hJensen
  · exact hφ_int

/-- **Convex functions of martingales are submartingales.** Let $\mu$ be a probability measure,
let $(\mathcal{F}_n)_{n \in \mathbb{N}}$ be a filtration, and let $(X_n)_{n \in \mathbb{N}}$ be a
real-valued martingale with respect to $(\mathcal{F}_n)$ and $\mu$. Let
$\varphi : \mathbb{R} \to \mathbb{R}$ be convex, and suppose $\varphi(X_n)$ is integrable for every
$n$. Then $(\varphi(X_n))_{n \in \mathbb{N}}$ is a submartingale with respect to $(\mathcal{F}_n)$
and $\mu$.

Source: Lecture 26/27, martingale observations. -/
theorem Martingale.submartingale_comp_convex
    [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0} {X : ℕ → Ω → ℝ}
    (hmart : Martingale X ℱ μ)
    {φ : ℝ → ℝ} (hφ_convex : ConvexOn ℝ Set.univ φ)
    (hφ_int : ∀ n, Integrable (fun ω => φ (X n ω)) μ) :
    Submartingale (fun n ω => φ (X n ω)) ℱ μ := by
  refine submartingale_comp_convex_of_le_comp_condExp hmart.stronglyAdapted hmart.integrable
    hφ_convex hφ_int fun i j hij => ?_
  have hcondexp : μ[X j | ℱ i] =ᵐ[μ] X i := hmart.condExp_ae_eq hij
  filter_upwards [hcondexp] with ω hω
  simp [Function.comp, hω]

/-- **Convex nondecreasing functions preserve submartingales.** Let $\mu$ be a probability measure,
let $(\mathcal{F}_n)_{n \in \mathbb{N}}$ be a filtration, and let $(X_n)_{n \in \mathbb{N}}$ be a
real-valued submartingale with respect to $(\mathcal{F}_n)$ and $\mu$. Let
$\varphi : \mathbb{R} \to \mathbb{R}$ be convex and nondecreasing, and suppose $\varphi(X_n)$ is
integrable for every $n$. Then $(\varphi(X_n))_{n \in \mathbb{N}}$ is a submartingale with respect
to $(\mathcal{F}_n)$ and $\mu$.

Monotonicity is needed: a convex function of a submartingale need not be a submartingale. For
example, take $\varphi(x) = (x - 4)^2$ and a submartingale with $X_i = 2$ and $X_j = 3$ almost
surely for some $i < j$; then $\varphi(X_i) = 4 > 1 = \varphi(X_j)$. -/
theorem Submartingale.comp_convex_of_monotoneOn
    [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0} {X : ℕ → Ω → ℝ}
    (hsub : Submartingale X ℱ μ)
    {φ : ℝ → ℝ} (hφ_convex : ConvexOn ℝ Set.univ φ)
    (hφ_mono : MonotoneOn φ Set.univ)
    (hφ_int : ∀ n, Integrable (fun ω => φ (X n ω)) μ) :
    Submartingale (fun n ω => φ (X n ω)) ℱ μ := by
  refine submartingale_comp_convex_of_le_comp_condExp hsub.stronglyAdapted hsub.integrable
    hφ_convex hφ_int fun i j hij => ?_
  have hsub_cond : X i ≤ᵐ[μ] μ[X j | ℱ i] := hsub.condExp_ae_ge hij
  filter_upwards [hsub_cond] with ω hω
  exact hφ_mono (Set.mem_univ _) (Set.mem_univ _) hω

/-- **Concave functions of martingales are supermartingales.** Let $\mu$ be a probability measure,
let $(\mathcal{F}_n)_{n \in \mathbb{N}}$ be a filtration, and let $(X_n)_{n \in \mathbb{N}}$ be a
real-valued martingale with respect to $(\mathcal{F}_n)$ and $\mu$. Let
$\varphi : \mathbb{R} \to \mathbb{R}$ be concave, and suppose $\varphi(X_n)$ is integrable for
every $n$. Then $(\varphi(X_n))_{n \in \mathbb{N}}$ is a supermartingale with respect to
$(\mathcal{F}_n)$ and $\mu$. -/
theorem Martingale.supermartingale_comp_concave
    [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0} {X : ℕ → Ω → ℝ}
    (hmart : Martingale X ℱ μ)
    {φ : ℝ → ℝ} (hφ_concave : ConcaveOn ℝ Set.univ φ)
    (hφ_int : ∀ n, Integrable (fun ω => φ (X n ω)) μ) :
    Supermartingale (fun n ω => φ (X n ω)) ℱ μ := by
  have hsub : Submartingale (fun n ω => -φ (X n ω)) ℱ μ :=
    hmart.submartingale_comp_convex hφ_concave.neg fun n => (hφ_int n).neg
  simpa [Pi.neg_def] using hsub.neg

end MeasureTheory

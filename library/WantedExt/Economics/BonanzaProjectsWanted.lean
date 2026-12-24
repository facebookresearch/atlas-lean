/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Process.PoissonProcess
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.EReal.Operations
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic

/-!
# Bonanzas: benefits add and costs multiply
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace WantedExt.Economics.BonanzaProjects

/-- **Bonanzas: benefits add and costs multiply for projects with good outcomes.** Fix a growth
rate $g$, a rate of time preference $\delta$ and a coefficient of relative risk aversion $\eta > 1$
with $D = \delta + g(\eta - 1) > 0$. There are $m$ projects. If project $j$ is implemented, then at
the arrival times of a Poisson process $Q_j(t)$ of rate $\lambda_j \ge 0$, log consumption rises
permanently by random amounts $\varphi_{j,i} \ge 0$, identically distributed in $i$. For every
$t \ge 0$, the random variables $Q_1(t), \dots, Q_m(t)$ and $\varphi_{j,i}$ are independent. If the
set $S \subseteq \{1, \dots, m\}$ of projects is implemented, log consumption is

$$
c_t = \log C_t = gt + \sum_{j \in S} \sum_{i=1}^{Q_j(t)} \varphi_{j,i}.
$$

For real $\theta$ put

$$
\kappa^{(S)}(\theta) = g\theta +
\sum_{j \in S} \lambda_j \big( \mathbb{E}\, e^{\theta\varphi_{j,1}} - 1 \big)
\in (-\infty, +\infty],
$$

where a term with $\lambda_j = 0$ is $0$, and $\kappa = \kappa^{(\varnothing)}$, so that
$D = \delta - \kappa(1 - \eta)$. Welfare is
$\mathbb{E}\int_0^\infty e^{-\delta t} C_t^{1-\eta}/(1-\eta)\, dt$; sacrificing a permanent fraction
of consumption, or paying permanent costs, multiplies $C_t$ by the fraction that remains.
Implementing project $j$ costs a permanent fraction $\tau_j \in [0, 1)$ of consumption. The
willingness to pay $w_S$ for $S$ is the permanent fraction of consumption whose sacrifice,
together with implementing $S$, leaves welfare at its level with no projects. Put
$B_j = (1 - w_j)^{1-\eta} - 1$, with $w_j$ the willingness to pay for $\{j\}$, and
$K_j = (1 - \tau_j)^{1-\eta} - 1$. The repository page states that:

1. For every $S$, welfare with $S$ implemented is finite and equals
   $1/((1-\eta)(\delta - \kappa^{(S)}(1-\eta)))$, with $\delta - \kappa^{(S)}(1-\eta) \ge D$. The
   willingness to pay $w_S \in [0, 1)$ is determined by
   $(1 - w_S)^{1-\eta} = (\delta - \kappa^{(S)}(1-\eta))/(\delta - \kappa(1-\eta))$.
2. Benefits add: $(1 - w_S)^{1-\eta} - 1 = \sum_{j \in S} B_j$.
3. Costs multiply: welfare with $S$ implemented and the costs $\tau_j$, $j \in S$, paid is
   $\prod_{j \in S}(1 + K_j)/((1 - \eta) D (1 + \sum_{j \in S} B_j))$, so a set $S$ maximizes it if
   and only if it maximizes $V(S) = (1 + \sum_{j \in S} B_j)/\prod_{j \in S}(1 + K_j)$, with
   $V(\varnothing) = 1$.

The indexing of the projects and of the jumps of each project from $0$, the reading of the counts
$Q_j(t)$ as real numbers in the independence condition, and welfare as an extended real number in
$[-\infty, 0]$ are introduced here.

Source: as stated on the repository page
[Bonanzas: benefits add and costs multiply for projects with good outcomes](https://github.com/facebookresearch/atlas-lean/blob/7498ee4815af2f3e81214856ed624b3d4efc6377/graph/roadmap/Economics/environmental-and-resource-economics/averting-multiple-catastrophes/bonanzas-benefits-add-and-costs-multiply.md),
which credits [I. W. R. Martin and R. S. Pindyck, *Averting catastrophes: the strange economics of
Scylla and Charybdis* (author's final accepted version (LSE Research Online), Section IV.C
(Bonanzas), accepted manuscript, PDF pages 29–30, printed pages 27–28)][martin2015averting] (not
read; unverified). -/
public theorem_wanted bonanzas_benefits_add_costs_multiply {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (g δ η : ℝ) (hη : 1 < η)
    (hD : 0 < δ + g * (η - 1)) (m : ℕ) (rate : Fin m → ℝ≥0) (Q : Fin m → ℝ≥0 → Ω → ℕ)
    (hQ : ∀ j, IsPoissonProcess (Q j) (rate j) P) (φ : Fin m → ℕ → Ω → ℝ)
    (hφ_meas : ∀ j i, Measurable (φ j i)) (hφ_nonneg : ∀ j i ω, 0 ≤ φ j i ω)
    (hφ_ident : ∀ j i, IdentDistrib (φ j i) (φ j 0) P P)
    (hindep : ∀ t : ℝ≥0, iIndepFun (fun k : Fin m ⊕ (Fin m × ℕ) =>
      Sum.elim (fun j ω => (Q j t ω : ℝ)) (fun p ω => φ p.1 p.2 ω) k) P)
    (τ : Fin m → ℝ) (hτ : ∀ j, τ j ∈ Set.Ico (0 : ℝ) 1) :
    let κ : Finset (Fin m) → ℝ → EReal := fun S θ =>
      ((g * θ : ℝ) : EReal) + ∑ j ∈ S, ((rate j : ℝ) : EReal) *
        (((∫⁻ ω, ENNReal.ofReal (Real.exp (θ * φ j 0 ω)) ∂P : ℝ≥0∞) : EReal) - 1)
    let C : Finset (Fin m) → ℝ → Ω → ℝ := fun S t ω =>
      Real.exp (g * t + ∑ j ∈ S, ∑ i ∈ Finset.range (Q j t.toNNReal ω), φ j i ω)
    let welfare : Finset (Fin m) → ℝ → EReal := fun S a =>
      ((∫⁻ ω, (∫⁻ t in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (Real.exp (-(δ * t)) * (a * C S t ω) ^ (1 - η))) ∂P : ℝ≥0∞) : EReal) *
        (((1 - η)⁻¹ : ℝ) : EReal)
    let IsWillingnessToPay : Finset (Fin m) → ℝ → Prop := fun S w =>
      w ∈ Set.Ico (0 : ℝ) 1 ∧ welfare S (1 - w) = welfare ∅ 1
    let D : ℝ := δ + g * (η - 1)
    let K : Fin m → ℝ := fun j => (1 - τ j) ^ (1 - η) - 1
    (∀ S : Finset (Fin m), ∃ d : ℝ, (δ : EReal) - κ S (1 - η) = d ∧ D ≤ d ∧
      welfare S 1 = ((1 / ((1 - η) * d) : ℝ) : EReal) ∧ (∃! w, IsWillingnessToPay S w) ∧
      ∀ w ∈ Set.Ico (0 : ℝ) 1, IsWillingnessToPay S w ↔ (1 - w) ^ (1 - η) = d / D) ∧
    ∀ wj : Fin m → ℝ, (∀ j, IsWillingnessToPay {j} (wj j)) →
      let B : Fin m → ℝ := fun j => (1 - wj j) ^ (1 - η) - 1
      let V : Finset (Fin m) → ℝ := fun S => (1 + ∑ j ∈ S, B j) / ∏ j ∈ S, (1 + K j)
      (∀ S w, IsWillingnessToPay S w → (1 - w) ^ (1 - η) - 1 = ∑ j ∈ S, B j) ∧
      (∀ S, welfare S (∏ j ∈ S, (1 - τ j)) =
        ((∏ j ∈ S, (1 + K j)) / ((1 - η) * D * (1 + ∑ j ∈ S, B j)) : ℝ)) ∧
      V ∅ = 1 ∧
      ∀ S, (∀ S', welfare S' (∏ j ∈ S', (1 - τ j)) ≤ welfare S (∏ j ∈ S, (1 - τ j))) ↔
        ∀ S', V S' ≤ V S

end WantedExt.Economics.BonanzaProjects

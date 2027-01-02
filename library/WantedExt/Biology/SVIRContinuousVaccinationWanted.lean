/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.LinearAlgebra.Matrix.Notation

@[expose] public section

namespace WantedExt.Biology.SVIRContinuousVaccinationWanted

open Filter
open scoped Topology
open MathlibExt.Biology.Epidemiology.NextGenerationMatrix

local notation "SVIState" => (Fin 3 → ℝ)

/-- **Local stability and endemic equilibrium of the SVIR model with continuous vaccination.**
The transmission, recovery, immunization and birth-death rates
$\beta,\beta_1,\gamma,\gamma_1,\mu$ are positive; the vaccination rate $\alpha$ is
nonnegative and may vanish. On the simplex $S,V,I,R\geq 0$, $S+V+I+R=1$, the four
rates sum to zero, so $R$ is recovered from $(S,V,I)$.

Write $a(i)=\mu+\alpha+\beta i$, $b(i)=\mu+\gamma_1+\beta_1 i$, and
$E(i)=(\mu/a(i),\alpha\mu/(a(i)b(i)),i)$. The unique disease-free equilibrium is
$E(0)=(S_0,V_0,0)$. The next-generation reproduction number is
$R_0^C=(\beta S_0+\beta_1 V_0)/(\gamma+\mu)$. Relative to the feasible simplex,
$E(0)$ is locally asymptotically stable if $R_0^C<1$ and unstable if $R_0^C>1$.

An endemic equilibrium, meaning one with $I>0$, exists exactly when $R_0^C>1$.
It is then unique and locally asymptotically stable. It equals $E(I_+)$, where
$I_+$ is the unique positive root of
$(\gamma+\mu)a(i)b(i)-\mu\beta b(i)-\alpha\mu\beta_1=0$.
Local asymptotic stability includes forward solution existence from all sufficiently
nearby feasible initial states, as well as stability and convergence.

Sources: X. Liu, Y. Takeuchi and S. Iwami, “SVIR epidemic models with vaccination
strategies”, Journal of Theoretical Biology 253 (2008), 1–11; A. Ramponi and
M. E. Tessitore, “The economic cost of social distancing during a pandemic: an optimal
control approach in the SVIR model”, Decisions in Economics and Finance 48 (2025),
485–516, arXiv:2208.04908. -/
theorem_wanted equilibria_and_local_stability
    (β β₁ γ γ₁ α μ : ℝ)
    (_hβ : 0 < β) (_hβ₁ : 0 < β₁) (_hγ : 0 < γ) (_hγ₁ : 0 < γ₁)
    (_hα : 0 ≤ α) (_hμ : 0 < μ) :
    let recovered (x : SVIState) : ℝ := 1 - (x 0 + x 1 + x 2)
    let feasible (x : SVIState) : Prop := (∀ j, 0 ≤ x j) ∧ 0 ≤ recovered x
    let f (x : SVIState) : SVIState :=
      ![μ - β * x 0 * x 2 - (α + μ) * x 0,
        α * x 0 - β₁ * x 1 * x 2 - (γ₁ + μ) * x 1,
        β * x 0 * x 2 + β₁ * x 1 * x 2 - (γ + μ) * x 2]
    let equilibrium (x : SVIState) : Prop := feasible x ∧ f x = 0
    let endemic (x : SVIState) : Prop := equilibrium x ∧ 0 < x 2
    let solvesOn (J : Set ℝ) (x : ℝ → SVIState) : Prop :=
      ∀ t ∈ J, feasible (x t) ∧ HasDerivWithinAt x (f (x t)) J t
    let stable (e : SVIState) : Prop :=
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ (T : ℝ) (x : ℝ → SVIState), 0 ≤ T → solvesOn (Set.Icc 0 T) x →
          dist (x 0) e < δ → dist (x T) e < ε
    let locallyAS (e : SVIState) : Prop :=
      stable e ∧ ∃ r : ℝ, 0 < r ∧
        ∀ p : SVIState, feasible p → dist p e < r →
          (∃ x : ℝ → SVIState, x 0 = p ∧ solvesOn (Set.Ici 0) x) ∧
          ∀ x : ℝ → SVIState, x 0 = p → solvesOn (Set.Ici 0) x →
            Tendsto x atTop (𝓝 e)
    let a (i : ℝ) : ℝ := μ + α + β * i
    let b (i : ℝ) : ℝ := μ + γ₁ + β₁ * i
    let E (i : ℝ) : SVIState := ![μ / a i, α * μ / (a i * b i), i]
    let e₀ := E 0
    let oneI : Matrix (Fin 1) (Fin 1) ℝ := 1
    let rC := R0 ((β * e₀ 0 + β₁ * e₀ 1) • oneI) ((γ + μ) • oneI)
    let q (i : ℝ) : ℝ := (γ + μ) * a i * b i - μ * β * b i - α * μ * β₁
    (∀ x : SVIState, feasible x →
      f x 0 + f x 1 + f x 2 + (γ₁ * x 1 + γ * x 2 - μ * recovered x) = 0) ∧
    rC = μ * β / ((μ + α) * (μ + γ)) +
      α * μ * β₁ / ((μ + γ₁) * (μ + α) * (μ + γ)) ∧
    equilibrium e₀ ∧
    (∀ x : SVIState, equilibrium x → x 2 = 0 → x = e₀) ∧
    (rC < 1 → locallyAS e₀) ∧
    (1 < rC → ¬ stable e₀) ∧
    (∀ x : SVIState, endemic x → 1 < rC) ∧
    (1 < rC → ∃ i : ℝ, 0 < i ∧ q i = 0 ∧
      (∀ j : ℝ, 0 < j → q j = 0 → j = i) ∧
      endemic (E i) ∧
      (∀ x : SVIState, endemic x → x = E i) ∧
      locallyAS (E i))

end WantedExt.Biology.SVIRContinuousVaccinationWanted

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Basic
public import MathlibExt.GameTheory.StrategicGame

/-!
# The coarsened antibiotic-treatment game

Two physicians share an antibiotic stock depleted by each treatment; coarsening the
diagnostic signal to high/low can make treating only high-signal patients an equilibrium.

This module gives the game, its stationary Markov rules, the values and Markov perfection; the
module `Domains.Biology.Epidemiology.CoarsenedSignalMarkovPerfect` proves when the high-signal
profile is Markov perfect, `highOnlyProfile_isMarkovPerfect_iff`.
-/

@[expose] public section

namespace WantedExt.Biology.CoarsenedSignalEquilibriumWanted

/-- Coarsened antibiotic-treatment game. Two physicians (`Fin 2`) each see one patient per
period; the E-state counts remaining antibiotic doses. The continuous diagnostic signal has
been coarsened to high/low at threshold `T`: `F T` is the probability of a low signal and
`pH` (`pL`) the induced posterior of a high (low) signal. Effectiveness per dose is `α`;
`r1` and `r2` are the utilities of a bacterial infection without and with effective
treatment. -/
structure DichotomousGame where
  /-- The effectiveness per dose. -/
  α : ℝ
  /-- The utility of a bacterial infection without effective treatment. -/
  r1 : ℝ
  /-- The utility of a bacterial infection with effective treatment. -/
  r2 : ℝ
  /-- The probability `F t` of a low signal when the threshold is `t`. -/
  F : ℝ → ℝ
  /-- The threshold at which the diagnostic signal is coarsened to high/low. -/
  T : ℝ
  /-- The posterior induced by a high signal. -/
  pH : ℝ
  /-- The posterior induced by a low signal. -/
  pL : ℝ

/-- A stationary Markov decision rule for one E-state: treat every patient or only
high-signal patients. -/
inductive TreatRule where
  | treatAll : TreatRule
  | highOnly : TreatRule

/-- Prior probability `P(B)` of bacterial infection: the mixture
`(1 - F T) * pH + F T * pL` of the induced posteriors. -/
def priorProb (G : DichotomousGame) : ℝ :=
  (1 - G.F G.T) * G.pH + G.F G.T * G.pL

/-- Probability that physician `i` treats his patient in E-state `k`: `1` under `treatAll`,
and `1 - F T` (the probability of a high signal) under `highOnly`. -/
def treatProb (G : DichotomousGame) (σ : Fin 2 → ℕ → TreatRule) (i : Fin 2) (k : ℕ) : ℝ :=
  match σ i k with
  | .treatAll => 1
  | .highOnly => 1 - G.F G.T

/-- Expected infection posterior of physician `i`'s patient conditional on treating in
E-state `k`: the prior `P(B)` under `treatAll` and the high-signal posterior under
`highOnly`. -/
def treatPost (G : DichotomousGame) (σ : Fin 2 → ℕ → TreatRule) (i : Fin 2) (k : ℕ) : ℝ :=
  match σ i k with
  | .treatAll => priorProb G
  | .highOnly => G.pH

/-- Physician `i`'s immediate expected payoff in E-state `k`: treatment probability times
treated posterior times effectiveness `k * α` times the utility gain `r2 - r1`, from
`u(p, k) = p * k * α * (r2 - r1)`; withholding yields `0`. -/
def immediate (G : DichotomousGame) (σ : Fin 2 → ℕ → TreatRule) (i : Fin 2) (k : ℕ) : ℝ :=
  treatProb G σ i k * treatPost G σ i k * (k : ℝ) * G.α * (G.r2 - G.r1)

/-- The probability `q₀(k) q₁(k)` that both physicians treat in E-state `k` (independent
signals), where `qᵢ(k)` is physician `i`'s treatment probability; the next E-state is `k - 2`. -/
def probBoth (G : DichotomousGame) (σ : Fin 2 → ℕ → TreatRule) (k : ℕ) : ℝ :=
  treatProb G σ 0 k * treatProb G σ 1 k

/-- The probability `q₀(k) (1 - q₁(k)) + q₁(k) (1 - q₀(k))` that exactly one physician treats in
E-state `k`, where `qᵢ(k)` is physician `i`'s treatment probability; the next E-state is
`k - 1`. -/
def probOne (G : DichotomousGame) (σ : Fin 2 → ℕ → TreatRule) (k : ℕ) : ℝ :=
  treatProb G σ 0 k * (1 - treatProb G σ 1 k) +
    treatProb G σ 1 k * (1 - treatProb G σ 0 k)

/-- The probability `(1 - q₀(k)) (1 - q₁(k))` that neither physician treats in E-state `k`, where
`qᵢ(k)` is physician `i`'s treatment probability; the E-state stays at `k`. -/
def probNone (G : DichotomousGame) (σ : Fin 2 → ℕ → TreatRule) (k : ℕ) : ℝ :=
  (1 - treatProb G σ 0 k) * (1 - treatProb G σ 1 k)

/-- One step of the recursion for physician `i`'s value in E-state `k`, given values `v₁` and
`v₂` in E-states `k - 1` and `k - 2`: `(uᵢ(k) + P₁(k) v₁ + P₂(k) v₂) / (1 - P₀(k))`, where
`uᵢ(k)` is the immediate payoff and `P₂`, `P₁`, `P₀` are the probabilities that both, exactly
one and neither physician treats. -/
noncomputable def bellmanStep (G : DichotomousGame) (σ : Fin 2 → ℕ → TreatRule)
    (i : Fin 2) (k : ℕ) (vSub1 vSub2 : ℝ) : ℝ :=
  (immediate G σ i k + probOne G σ k * vSub1 + probBoth G σ k * vSub2) /
    (1 - probNone G σ k)

/-- Physician `i`'s expected total payoff `vᵢ(k)` from E-state `k` under the stationary profile
`σ`: `vᵢ(0) = 0` (the game ends), `vᵢ(1)` is the recursion step at `k = 1` with `v₁ = v₂ = vᵢ(0)`,
and `vᵢ(n + 2)` is the step at `k = n + 2` with `v₁ = vᵢ(n + 1)` and `v₂ = vᵢ(n)`. -/
noncomputable def totalValue (G : DichotomousGame) (σ : Fin 2 → ℕ → TreatRule)
    (i : Fin 2) : ℕ → ℝ
  | 0 => 0
  | 1 => bellmanStep G σ i 1 (totalValue G σ i 0) (totalValue G σ i 0)
  | (n + 2) => bellmanStep G σ i (n + 2) (totalValue G σ i (n + 1)) (totalValue G σ i n)

/-- The E-state-`k` continuation game: each physician chooses a stationary Markov rule and
is paid his expected total payoff from `k`. -/
noncomputable def continuationGame (G : DichotomousGame) (k : ℕ) :
    MathlibExt.GameTheory.StrategicGame (Fin 2) (fun _ => ℕ → TreatRule) where
  payoff := fun i σ => totalValue G σ i k
  strategy_nonempty := fun _ => ⟨fun _ => .highOnly⟩

/-- The symmetric high-signal profile: both physicians treat only high-signal patients in
every E-state. -/
def highOnlyProfile : Fin 2 → ℕ → TreatRule := fun _ _ => .highOnly

/-- Markov perfection: `σ` is a Nash equilibrium of every E-state continuation game, that is,
no physician gains from any unilateral deviation to another stationary Markov rule from any
E-state `0, …, M`. -/
def IsMarkovPerfect (G : DichotomousGame) (M : ℕ) (σ : Fin 2 → ℕ → TreatRule) : Prop :=
  ∀ k : Fin (M + 1), (continuationGame G k.val).IsNash σ

end WantedExt.Biology.CoarsenedSignalEquilibriumWanted

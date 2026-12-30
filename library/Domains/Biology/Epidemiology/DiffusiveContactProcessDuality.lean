/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.Path
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Logic.Function.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Defs.Filter

import all MathlibExt.Probability.Process.ContinuousTimeMarkovChain.Path
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.FieldSimp
import MathlibExt.Probability.FiniteMarkovChainConvergence
import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.JumpChainLaw
import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.Stationary
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Duality of the diffusive contact process with open boundaries

* `WantedExt.Biology.Epidemiology.DiffusiveContactProcessDualityWanted.dcp_duality`
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.DiffusiveContactProcessDualityWanted

open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped ENNReal Matrix NNReal

/-- A configuration on the chain of `n + 1` sites: `η x ∈ {0, 1}` with `0`
healthy and `1` infected (`Ω_N` in §2.1).

Source: C. Franceschini, E. Saada, G. M. Schütz and S. Velasco, "Duality for some models of
epidemic spreading", Stochastic Processes and their Applications 191 (2026), 104773,
doi:10.1016/j.spa.2025.104773 (numbering of arXiv:2408.15613). -/
abbrev Config (n : ℕ) := Fin (n + 1) → Fin 2

/-- Dual configurations: particles absorbed in the left sink, the bulk
configuration, and particles absorbed in the right sink (`Ω_N^dual` in (2.19)).

Source: C. Franceschini, E. Saada, G. M. Schütz and S. Velasco, "Duality for some models of
epidemic spreading", Stochastic Processes and their Applications 191 (2026), 104773,
doi:10.1016/j.spa.2025.104773 (numbering of arXiv:2408.15613). -/
abbrev DualConfig (n : ℕ) := ℕ × (Fin (n + 1) → Fin 2) × ℕ

/-- Marker states of the dual chain: the bulk configuration together with a
marker recording the most recent absorption (`0` for none or a bulk move,
`1` for a left absorption, `2` for a right absorption). -/
abbrev DualMarker (n : ℕ) := Config n × Fin 3

/-- The occupation number of site `x` as a real number (`η_x` in §2.1).

Source: C. Franceschini, E. Saada, G. M. Schütz and S. Velasco, "Duality for some models of
epidemic spreading", Stochastic Processes and their Applications 191 (2026), 104773,
doi:10.1016/j.spa.2025.104773 (numbering of arXiv:2408.15613). -/
noncomputable def occ {n : ℕ} (η : Config n) (x : Fin (n + 1)) : ℝ :=
  ((η x).val : ℝ)

/-- Flip the occupation at site `x` (`η^x` in (2.3)).

Source: C. Franceschini, E. Saada, G. M. Schütz and S. Velasco, "Duality for some models of
epidemic spreading", Stochastic Processes and their Applications 191 (2026), 104773,
doi:10.1016/j.spa.2025.104773 (numbering of arXiv:2408.15613). -/
def flip {n : ℕ} (η : Config n) (x : Fin (n + 1)) : Config n :=
  Function.update η x (1 - η x)

/-- Move a particle from `x` to `y` (`η^{x,y}` in (2.8)): sets `x` to `0` and
`y` to `1`. It is used only with rate `η_x (1 - η_y)`, i.e. when `η_x = 1` and
`η_y = 0`, where it agrees with (2.8).

Source: C. Franceschini, E. Saada, G. M. Schütz and S. Velasco, "Duality for some models of
epidemic spreading", Stochastic Processes and their Applications 191 (2026), 104773,
doi:10.1016/j.spa.2025.104773 (numbering of arXiv:2408.15613). -/
def move {n : ℕ} (η : Config n) (x y : Fin (n + 1)) : Config n :=
  Function.update (Function.update η x 0) y 1

/-- The duality function `D(η, ξ)` of (2.20)–(2.21):
`(γ/(α+γ))^ξ₀ ∏_x (1-η_x)^ξ_x (β/(β+δ))^ξ_{N+1}`.

Source: C. Franceschini, E. Saada, G. M. Schütz and S. Velasco, "Duality for some models of
epidemic spreading", Stochastic Processes and their Applications 191 (2026), 104773,
doi:10.1016/j.spa.2025.104773 (numbering of arXiv:2408.15613). -/
noncomputable def dualityFun {n : ℕ} (α γ β δ : ℝ) (η : Config n)
    (ξ : DualConfig n) : ℝ :=
  (γ / (α + γ)) ^ ξ.1 * (∏ x, (1 - occ η x) ^ (ξ.2.1 x).val) *
    (β / (β + δ)) ^ ξ.2.2

/-- The total rate at which site `x` flips in the bulk contact process:
recovery at rate `η_x` plus infection at rate `λ(1-η_x)` times the number of
infected neighbours (the rate in (2.2)).

Source: C. Franceschini, E. Saada, G. M. Schütz and S. Velasco, "Duality for some models of
epidemic spreading", Stochastic Processes and their Applications 191 (2026), 104773,
doi:10.1016/j.spa.2025.104773 (numbering of arXiv:2408.15613). -/
noncomputable def cpFlipRate {n : ℕ} (lam : ℝ) (η : Config n)
    (x : Fin (n + 1)) : ℝ :=
  occ η x + lam * (1 - occ η x) *
    (∑ y, if y.val + 1 = x.val ∨ x.val + 1 = y.val then occ η y else 0)

/-- The contact-process generator `ℒ^CP` of (2.2), in uniform neighbour-sum
form: site `x` flips at rate `η_x + λ(1-η_x)∑_{y ~ x} η_y`. For `N ≥ 2` this is
(2.2); for `N = 1` the neighbour sums are empty.

Source: C. Franceschini, E. Saada, G. M. Schütz and S. Velasco, "Duality for some models of
epidemic spreading", Stochastic Processes and their Applications 191 (2026), 104773,
doi:10.1016/j.spa.2025.104773 (numbering of arXiv:2408.15613). -/
noncomputable def cpGen {n : ℕ} (lam : ℝ) (f : Config n → ℝ) (η : Config n) : ℝ :=
  ∑ x, cpFlipRate lam η x * (f (flip η x) - f η)

/-- The SSEP generator `ℒ^SSEP` of (2.6)–(2.7): the sum over bonds `(x, x+1)`
of both jump directions.

Source: C. Franceschini, E. Saada, G. M. Schütz and S. Velasco, "Duality for some models of
epidemic spreading", Stochastic Processes and their Applications 191 (2026), 104773,
doi:10.1016/j.spa.2025.104773 (numbering of arXiv:2408.15613). -/
noncomputable def ssepGen {n : ℕ} (f : Config n → ℝ) (η : Config n) : ℝ :=
  ∑ x, ∑ y, if x.val + 1 = y.val then
    (occ η x * (1 - occ η y) * (f (move η x y) - f η) +
      occ η y * (1 - occ η x) * (f (move η y x) - f η))
  else 0

/-- The left-reservoir generator `ℒ_-` of (2.9): site `1` flips at rate
`α(1-η_1) + γη_1`.

Source: C. Franceschini, E. Saada, G. M. Schütz and S. Velasco, "Duality for some models of
epidemic spreading", Stochastic Processes and their Applications 191 (2026), 104773,
doi:10.1016/j.spa.2025.104773 (numbering of arXiv:2408.15613). -/
noncomputable def leftGen {n : ℕ} (α γ : ℝ) (f : Config n → ℝ)
    (η : Config n) : ℝ :=
  (α * (1 - occ η 0) + γ * occ η 0) * (f (flip η 0) - f η)

/-- The right-reservoir generator `ℒ_+` of (2.10): site `N` flips at rate
`δ(1-η_N) + βη_N`.

Source: C. Franceschini, E. Saada, G. M. Schütz and S. Velasco, "Duality for some models of
epidemic spreading", Stochastic Processes and their Applications 191 (2026), 104773,
doi:10.1016/j.spa.2025.104773 (numbering of arXiv:2408.15613). -/
noncomputable def rightGen {n : ℕ} (β δ : ℝ) (f : Config n → ℝ)
    (η : Config n) : ℝ :=
  (δ * (1 - occ η (Fin.last n)) + β * occ η (Fin.last n)) *
    (f (flip η (Fin.last n)) - f η)

/-- The open-DCP generator `ℒ^DCP = ℒ_- + ℒ^CP + 𝒟ℒ^SSEP + ℒ_+` of (2.11).

Source: C. Franceschini, E. Saada, G. M. Schütz and S. Velasco, "Duality for some models of
epidemic spreading", Stochastic Processes and their Applications 191 (2026), 104773,
doi:10.1016/j.spa.2025.104773 (numbering of arXiv:2408.15613). -/
noncomputable def dcpGen {n : ℕ} (lam D α γ β δ : ℝ) (f : Config n → ℝ)
    (η : Config n) : ℝ :=
  leftGen α γ f η + cpGen lam f η + D * ssepGen f η + rightGen β δ f η

/-- The dual left-boundary generator `ℒ_-^Dual` of (2.23): a particle at site
`1` jumps into the left sink at rate `α + γ`.

Source: C. Franceschini, E. Saada, G. M. Schütz and S. Velasco, "Duality for some models of
epidemic spreading", Stochastic Processes and their Applications 191 (2026), 104773,
doi:10.1016/j.spa.2025.104773 (numbering of arXiv:2408.15613). -/
noncomputable def dualLeftGen {n : ℕ} (α γ : ℝ) (f : DualConfig n → ℝ)
    (ξ : DualConfig n) : ℝ :=
  (α + γ) * ((ξ.2.1 0).val : ℝ) *
    (f (ξ.1 + 1, Function.update ξ.2.1 0 0, ξ.2.2) - f ξ)

/-- The dual right-boundary generator `ℒ_+^Dual` of (2.24): a particle at site
`N` jumps into the right sink at rate `β + δ` (written `(δ + β)` there).

Source: C. Franceschini, E. Saada, G. M. Schütz and S. Velasco, "Duality for some models of
epidemic spreading", Stochastic Processes and their Applications 191 (2026), 104773,
doi:10.1016/j.spa.2025.104773 (numbering of arXiv:2408.15613). -/
noncomputable def dualRightGen {n : ℕ} (β δ : ℝ) (f : DualConfig n → ℝ)
    (ξ : DualConfig n) : ℝ :=
  (β + δ) * ((ξ.2.1 (Fin.last n)).val : ℝ) *
    (f (ξ.1, Function.update ξ.2.1 (Fin.last n) 0, ξ.2.2 + 1) - f ξ)

/-- The dual generator `ℒ^DCP,Dual = ℒ_-^Dual + ℒ^CP + 𝒟ℒ^SSEP + ℒ_+^Dual` of
(2.22): the bulk contact and exclusion generators act on the `{0,1\}` component
with the sink counts fixed.

Source: C. Franceschini, E. Saada, G. M. Schütz and S. Velasco, "Duality for some models of
epidemic spreading", Stochastic Processes and their Applications 191 (2026), 104773,
doi:10.1016/j.spa.2025.104773 (numbering of arXiv:2408.15613). -/
noncomputable def dualGen {n : ℕ} (lam D α γ β δ : ℝ) (f : DualConfig n → ℝ)
    (ξ : DualConfig n) : ℝ :=
  dualLeftGen α γ f ξ + cpGen lam (fun bulk => f (ξ.1, bulk, ξ.2.2)) ξ.2.1 +
    D * ssepGen (fun bulk => f (ξ.1, bulk, ξ.2.2)) ξ.2.1 + dualRightGen β δ f ξ

open Classical in
/-- The jump rate `η → η'` of the open DCP: the sum of
`cpFlipRate λ η x + [x = 1] (α (1 - η_1) + γ η_1) + [x = N] (δ (1 - η_N) + β η_N)` over the
sites `x` with `η' = η^x` (`flip η x`), of `𝒟 η_x (1 - η_{x+1})` over the bonds `(x, x + 1)`
with `η' = move η x (x + 1)`, and of `𝒟 η_{x+1} (1 - η_x)` over the bonds with
`η' = move η (x + 1) x`. -/
noncomputable def dcpJumpRate (n : ℕ) (lam D α γ β δ : ℝ) (η η' : Config n) : ℝ :=
  (∑ x, if η' = flip η x then
      cpFlipRate lam η x
        + (if x = 0 then α * (1 - occ η 0) + γ * occ η 0 else 0)
        + (if x = Fin.last n then
            δ * (1 - occ η (Fin.last n)) + β * occ η (Fin.last n) else 0)
    else 0)
  + (∑ x, ∑ y, if x.val + 1 = y.val ∧ η' = move η x y then
      D * (occ η x * (1 - occ η y)) else 0)
  + (∑ x, ∑ y, if x.val + 1 = y.val ∧ η' = move η y x then
      D * (occ η y * (1 - occ η x)) else 0)

open Classical in
/-- The rate matrix of the open DCP: off the diagonal the jump rates `dcpJumpRate`, on the
diagonal minus the total rate out. -/
noncomputable def dcpRateMatrix (n : ℕ) (lam D α γ β δ : ℝ) :
    Matrix (Config n) (Config n) ℝ :=
  fun η η' => if η' = η then
    -∑ η'' ∈ univ.erase η, dcpJumpRate n lam D α γ β δ η η'' else
    dcpJumpRate n lam D α γ β δ η η'

open Classical in
/-- The jump rate `s → s'` of the dual marker chain from `s = (b, m)`: the sum of
`cpFlipRate λ b x` over the sites `x` with `s' = (flip b x, 0)`, of `𝒟 b_x (1 - b_{x+1})` over
the bonds `(x, x + 1)` with `s' = (move b x (x + 1), 0)` and of `𝒟 b_{x+1} (1 - b_x)` over the
bonds with `s' = (move b (x + 1) x, 0)`, plus `(α + γ) b_1` if `s'` is `b` with site `1` emptied
and marker `1`, plus `(β + δ) b_N` if `s'` is `b` with site `N` emptied and marker `2`. -/
noncomputable def dualMarkerJumpRate (n : ℕ) (lam D α γ β δ : ℝ)
    (s s' : DualMarker n) : ℝ :=
  (∑ x, if s' = (flip s.1 x, 0) then cpFlipRate lam s.1 x else 0)
  + (∑ x, ∑ y, if x.val + 1 = y.val ∧ s' = (move s.1 x y, 0) then
      D * (occ s.1 x * (1 - occ s.1 y)) else 0)
  + (∑ x, ∑ y, if x.val + 1 = y.val ∧ s' = (move s.1 y x, 0) then
      D * (occ s.1 y * (1 - occ s.1 x)) else 0)
  + (if s' = (Function.update s.1 0 0, 1) then (α + γ) * occ s.1 0 else 0)
  + (if s' = (Function.update s.1 (Fin.last n) 0, 2) then
      (β + δ) * occ s.1 (Fin.last n) else 0)

open Classical in
/-- The rate matrix of the dual marker chain: off the diagonal the jump rates
`dualMarkerJumpRate`, on the diagonal minus the total rate out. -/
noncomputable def dualMarkerRateMatrix (n : ℕ) (lam D α γ β δ : ℝ) :
    Matrix (DualMarker n) (DualMarker n) ℝ :=
  fun s s' => if s' = s then
    -∑ s'' ∈ univ.erase s, dualMarkerJumpRate n lam D α γ β δ s s'' else
    dualMarkerJumpRate n lam D α γ β δ s s'

open Classical in
/-- The jump rate `ξ → ξ'` of the dual process on `Ω_N^dual` from `ξ = (ℓ, b, r)`: the sum of
`cpFlipRate λ b x` over the sites `x` with `ξ' = (ℓ, flip b x, r)`, of `𝒟 b_x (1 - b_{x+1})`
over the bonds `(x, x + 1)` with `ξ' = (ℓ, move b x (x + 1), r)` and of `𝒟 b_{x+1} (1 - b_x)`
over the bonds with `ξ' = (ℓ, move b (x + 1) x, r)`, plus `(α + γ) b_1` if
`ξ' = (ℓ + 1, b with site 1 emptied, r)`, plus `(β + δ) b_N` if
`ξ' = (ℓ, b with site N emptied, r + 1)`. -/
noncomputable def dualJumpRate (n : ℕ) (lam D α γ β δ : ℝ)
    (ξ ξ' : DualConfig n) : ℝ :=
  (∑ x, if ξ' = (ξ.1, flip ξ.2.1 x, ξ.2.2) then cpFlipRate lam ξ.2.1 x else 0)
  + (∑ x, ∑ y, if x.val + 1 = y.val ∧ ξ' = (ξ.1, move ξ.2.1 x y, ξ.2.2) then
      D * (occ ξ.2.1 x * (1 - occ ξ.2.1 y)) else 0)
  + (∑ x, ∑ y, if x.val + 1 = y.val ∧ ξ' = (ξ.1, move ξ.2.1 y x, ξ.2.2) then
      D * (occ ξ.2.1 y * (1 - occ ξ.2.1 x)) else 0)
  + (if ξ' = (ξ.1 + 1, Function.update ξ.2.1 0 0, ξ.2.2) then
      (α + γ) * occ ξ.2.1 0 else 0)
  + (if ξ' = (ξ.1, Function.update ξ.2.1 (Fin.last n) 0, ξ.2.2 + 1) then
      (β + δ) * occ ξ.2.1 (Fin.last n) else 0)

open Classical in
/-- The rate matrix of the dual process on `Ω_N^dual`: off the diagonal the
jump rates, on the diagonal minus the total rate out. -/
noncomputable def dualRateMatrix (n : ℕ) (lam D α γ β δ : ℝ) :
    Matrix (DualConfig n) (DualConfig n) ℝ :=
  fun ξ ξ' => if ξ' = ξ then -∑' ξ'', dualJumpRate n lam D α γ β δ ξ ξ'' else
    dualJumpRate n lam D α γ β δ ξ ξ'

/-- A probability law `π` on configurations is stationary for `Q` if `π ᵥ* Q = 0`. -/
def IsDcpStationaryLaw (n : ℕ) (Q : Matrix (Config n) (Config n) ℝ)
    (π : Config n → ℝ) : Prop :=
  (∀ η, 0 ≤ π η) ∧ (∑ η, π η = 1) ∧ (π ᵥ* Q = 0)

/-- A probability law `π` on dual configurations is stationary for `Qd` if
`∑' ξ, π ξ * Qd ξ ξ' = 0` for every `ξ'`. -/
def IsDualStationaryLaw (n : ℕ) (Qd : Matrix (DualConfig n) (DualConfig n) ℝ)
    (π : DualConfig n → ℝ) : Prop :=
  (∀ ξ, 0 ≤ π ξ) ∧ (∑' ξ, π ξ = 1) ∧ (∀ ξ', ∑' ξ, π ξ * Qd ξ ξ' = 0)

/-- The dual started from one particle on each site of `A` and empty sinks. -/
def dualStartConfig (n : ℕ) (A : Finset (Fin (n + 1))) : DualConfig n :=
  (0, fun x => if x ∈ A then 1 else 0, 0)

open scoped Classical in
/-- The epoch index at time `t`: the `k` with `T k ≤ t < T (k + 1)` for the
jump times of the marker chain started from bulk `b`, and `0` when there is no such `k`. -/
noncomputable def dualEpoch (n : ℕ) (Qd : Matrix (DualMarker n) (DualMarker n) ℝ)
    (b : Config n) (ω : ℕ → (DualMarker n → DualMarker n) × ℝ) (t : ℝ≥0) : ℕ :=
  if h : ∃ k, (t : ℝ≥0∞) < ctmcJumpTime Qd (b, 0) ω (k + 1) then Nat.find h else 0

/-- The left sink count at time `t`: the number of completed marker transitions
into marker `1` (left absorptions) along the jump chain. -/
noncomputable def dualLeftCount (n : ℕ) (Qd : Matrix (DualMarker n) (DualMarker n) ℝ)
    (b : Config n) (ω : ℕ → (DualMarker n → DualMarker n) × ℝ) (t : ℝ≥0) : ℕ :=
  ((Finset.range (dualEpoch n Qd b ω t)).filter (fun k =>
    (ctmcJumpChain (b, 0) ω k).2 ≠ 1 ∧
    (ctmcJumpChain (b, 0) ω (k + 1)).2 = 1)).card

/-- The right sink count at time `t`: the number of completed marker transitions
into marker `2` (right absorptions) along the jump chain. -/
noncomputable def dualRightCount (n : ℕ)
    (Qd : Matrix (DualMarker n) (DualMarker n) ℝ)
    (b : Config n) (ω : ℕ → (DualMarker n → DualMarker n) × ℝ) (t : ℝ≥0) : ℕ :=
  ((Finset.range (dualEpoch n Qd b ω t)).filter (fun k =>
    (ctmcJumpChain (b, 0) ω k).2 ≠ 2 ∧
    (ctmcJumpChain (b, 0) ω (k + 1)).2 = 2)).card

/-- The dual path `(ξ_t)` of §2.3: the initial sinks plus the absorption counts
up to time `t`, and the bulk of the marker chain.

Source: C. Franceschini, E. Saada, G. M. Schütz and S. Velasco, "Duality for some models of
epidemic spreading", Stochastic Processes and their Applications 191 (2026), 104773,
doi:10.1016/j.spa.2025.104773 (numbering of arXiv:2408.15613). -/
noncomputable def dualPath (n : ℕ) (Qd : Matrix (DualMarker n) (DualMarker n) ℝ)
    (ξ : DualConfig n) (ω : ℕ → (DualMarker n → DualMarker n) × ℝ) (t : ℝ≥0) :
    DualConfig n :=
  (ξ.1 + dualLeftCount n Qd ξ.2.1 ω t, (ctmcPath Qd (ξ.2.1, 0) ω t).1,
    ξ.2.2 + dualRightCount n Qd ξ.2.1 ω t)

/-- The limiting left sink count `ξ₀(∞)`: the supremum over time of the left sink count, in
`[0, ∞]`. -/
noncomputable def dualLeftLimit (n : ℕ)
    (Qd : Matrix (DualMarker n) (DualMarker n) ℝ)
    (ξ : DualConfig n) (ω : ℕ → (DualMarker n → DualMarker n) × ℝ) : ℝ≥0∞ :=
  ⨆ t : ℝ≥0, ((dualPath n Qd ξ ω t).1 : ℝ≥0∞)

/-- The limiting right sink count `ξ_{N+1}(∞)`: the supremum over time of the right sink
count, in `[0, ∞]`. -/
noncomputable def dualRightLimit (n : ℕ)
    (Qd : Matrix (DualMarker n) (DualMarker n) ℝ)
    (ξ : DualConfig n) (ω : ℕ → (DualMarker n → DualMarker n) × ℝ) : ℝ≥0∞ :=
  ⨆ t : ℝ≥0, ((dualPath n Qd ξ ω t).2.2 : ℝ≥0∞)

section Helpers

variable {n : ℕ}

private def siteWeight (a b : Fin 2) : ℝ :=
  (1 - (a.val : ℝ)) ^ b.val

private def bulkWeight (a b : Config n) : ℝ :=
  ∏ x, siteWeight (a x) (b x)

-- Isolate the sites touched by a generator event.
private lemma weight_one_site (a b : Config n) (x : Fin (n + 1)) :
    bulkWeight a b = siteWeight (a x) (b x) *
      ∏ z ∈ univ.erase x, siteWeight (a z) (b z) := by
  exact (mul_prod_erase _ _ (mem_univ x)).symm

private lemma weight_two_sites (a b : Config n) (x y : Fin (n + 1)) (h : x ≠ y) :
    bulkWeight a b = siteWeight (a x) (b x) * siteWeight (a y) (b y) *
      ∏ z ∈ (univ.erase x).erase y, siteWeight (a z) (b z) := by
  rw [weight_one_site a b x, ← mul_prod_erase _ _ (mem_erase.mpr ⟨h.symm, mem_univ y⟩)]
  ring

private lemma flip_of_ne (a : Config n) {x z : Fin (n + 1)} (h : z ≠ x) :
    flip a x z = a z := by
  simp [flip, Function.update_of_ne h]

private lemma move_of_ne (a : Config n) {x y z : Fin (n + 1)}
    (hx : z ≠ x) (hy : z ≠ y) : move a x y z = a z := by
  simp [move, Function.update_of_ne hx, Function.update_of_ne hy]

private lemma one_site_eq (a b a' b' : Config n) (x : Fin (n + 1))
    (ha : ∀ z, z ≠ x → a' z = a z) (hb : ∀ z, z ≠ x → b' z = b z) :
    bulkWeight a' b' = siteWeight (a' x) (b' x) *
      ∏ z ∈ univ.erase x, siteWeight (a z) (b z) := by
  rw [weight_one_site]
  congr 1
  exact prod_congr rfl fun z hz => by rw [ha z (ne_of_mem_erase hz), hb z (ne_of_mem_erase hz)]

private lemma two_sites_eq (a b a' b' : Config n) (x y : Fin (n + 1)) (h : x ≠ y)
    (ha : ∀ z, z ≠ x → z ≠ y → a' z = a z)
    (hb : ∀ z, z ≠ x → z ≠ y → b' z = b z) :
    bulkWeight a' b' = siteWeight (a' x) (b' x) * siteWeight (a' y) (b' y) *
      ∏ z ∈ (univ.erase x).erase y, siteWeight (a z) (b z) := by
  rw [weight_two_sites _ _ _ _ h]
  congr 1
  refine prod_congr rfl fun z hz => ?_
  have hx := ne_of_mem_erase (mem_of_mem_erase hz)
  have hy := ne_of_mem_erase hz
  rw [ha z hx hy, hb z hx hy]

private lemma flip_one (a b : Config n) (x : Fin (n + 1)) :
    bulkWeight (flip a x) b = siteWeight (1 - a x) (b x) *
      ∏ z ∈ univ.erase x, siteWeight (a z) (b z) := by
  rw [one_site_eq a b _ _ x (fun _ hz => flip_of_ne a hz) (fun _ _ => rfl)]
  simp [flip]

private lemma dual_flip_one (a b : Config n) (x : Fin (n + 1)) :
    bulkWeight a (flip b x) = siteWeight (a x) (1 - b x) *
      ∏ z ∈ univ.erase x, siteWeight (a z) (b z) := by
  rw [one_site_eq a b _ _ x (fun _ _ => rfl) (fun _ hz => flip_of_ne b hz)]
  simp [flip]

private lemma recovery (a b : Config n) (x : Fin (n + 1)) :
    occ a x * (bulkWeight (flip a x) b - bulkWeight a b) =
      occ b x * (bulkWeight a (flip b x) - bulkWeight a b) := by
  rw [flip_one, dual_flip_one, weight_one_site a b x]
  unfold occ
  generalize a x = ax
  generalize b x = bx
  fin_cases ax <;> fin_cases bx <;> norm_num [siteWeight]

private lemma infection (a b : Config n) (x y : Fin (n + 1)) (h : x ≠ y) :
    (1 - occ a x) * occ a y * (bulkWeight (flip a x) b - bulkWeight a b) =
      (1 - occ b y) * occ b x * (bulkWeight a (flip b y) - bulkWeight a b) := by
  rw [two_sites_eq a b _ _ x y h (fun _ hx _ => flip_of_ne a hx) (fun _ _ _ => rfl),
    two_sites_eq a b _ _ x y h (fun _ _ _ => rfl) (fun _ _ hy => flip_of_ne b hy),
    weight_two_sites a b x y h]
  simp only [flip, Function.update_self, Function.update_of_ne h, Function.update_of_ne h.symm]
  unfold occ
  generalize a x = ax
  generalize a y = ay
  generalize b x = bx
  generalize b y = by'
  fin_cases ax <;> fin_cases ay <;> fin_cases bx <;> fin_cases by' <;>
    norm_num [siteWeight]

private lemma exclusion (a b : Config n) (x y : Fin (n + 1)) (h : x ≠ y) :
    occ a x * (1 - occ a y) * (bulkWeight (move a x y) b - bulkWeight a b) +
        occ a y * (1 - occ a x) * (bulkWeight (move a y x) b - bulkWeight a b) =
      occ b x * (1 - occ b y) * (bulkWeight a (move b x y) - bulkWeight a b) +
        occ b y * (1 - occ b x) * (bulkWeight a (move b y x) - bulkWeight a b) := by
  rw [two_sites_eq a b (move a x y) b x y h
      (fun _ hx hy => move_of_ne a hx hy) (fun _ _ _ => rfl),
    two_sites_eq a b (move a y x) b x y h
      (fun _ hx hy => move_of_ne a hy hx) (fun _ _ _ => rfl),
    two_sites_eq a b a (move b x y) x y h
      (fun _ _ _ => rfl) (fun _ hx hy => move_of_ne b hx hy),
    two_sites_eq a b a (move b y x) x y h
      (fun _ _ _ => rfl) (fun _ hx hy => move_of_ne b hy hx),
    weight_two_sites a b x y h]
  simp only [move, Function.update_self, Function.update_of_ne h, Function.update_of_ne h.symm]
  unfold occ
  generalize a x = ax
  generalize a y = ay
  generalize b x = bx
  generalize b y = by'
  fin_cases ax <;> fin_cases ay <;> fin_cases bx <;> fin_cases by' <;>
    norm_num [siteWeight]

private lemma boundary (a b : Config n) (x : Fin (n + 1)) (u v : ℝ) (h : u + v ≠ 0) :
    (u * (1 - occ a x) + v * occ a x) * (bulkWeight (flip a x) b - bulkWeight a b) =
      (u + v) * occ b x *
        (v / (u + v) * bulkWeight a (Function.update b x 0) - bulkWeight a b) := by
  rw [flip_one, one_site_eq a b a (Function.update b x 0) x
      (fun _ _ => rfl) (fun _ hz => Function.update_of_ne hz _ _),
    weight_one_site a b x]
  simp only [Function.update_self]
  unfold occ
  generalize a x = ax
  generalize b x = bx
  fin_cases ax <;> fin_cases bx <;> norm_num [siteWeight]
  all_goals field_simp [h]
  ring

private lemma cp_bulk_duality (lam : ℝ) (a b : Config n) :
    cpGen lam (fun a' => bulkWeight a' b) a = cpGen lam (bulkWeight a) b := by
  unfold cpGen cpFlipRate
  simp only [add_mul, sum_add_distrib]
  congr 1
  · exact sum_congr rfl fun x _ => recovery a b x
  · simp only [mul_sum, sum_mul]
    conv_lhs => rw [sum_comm]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    by_cases h : x.val + 1 = y.val ∨ y.val + 1 = x.val
    · rw [ite_eq_left h, ite_eq_left h.symm]
      have hxy : y ≠ x := by
        intro he
        subst y
        omega
      linear_combination lam * infection a b y x hxy
    · rw [ite_eq_right h, ite_eq_right (fun hh => h hh.symm)]
      simp

private lemma ssep_bulk_duality (a b : Config n) :
    ssepGen (fun a' => bulkWeight a' b) a = ssepGen (bulkWeight a) b := by
  unfold ssepGen
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  split_ifs with h
  · exact exclusion a b x y (fun he => by subst y; omega)
  · rfl

private lemma cp_scale (lam k : ℝ) (f : Config n → ℝ) (a : Config n) :
    cpGen lam (fun b => k * f b) a = k * cpGen lam f a := by
  unfold cpGen
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

private lemma ssep_scale (k : ℝ) (f : Config n → ℝ) (a : Config n) :
    ssepGen (fun b => k * f b) a = k * ssepGen f a := by
  unfold ssepGen
  simp only [mul_sum]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  split_ifs <;> ring

private lemma duality_weight (α γ β δ : ℝ) (a b : Config n) (l r : ℕ) :
    dualityFun α γ β δ a (l, b, r) =
      ((γ / (α + γ)) ^ l * (β / (β + δ)) ^ r) * bulkWeight a b := by
  unfold dualityFun bulkWeight siteWeight occ
  ring

private lemma gen_duality (lam D α γ β δ : ℝ) (hα : 0 < α) (hγ : 0 < γ)
    (hβ : 0 < β) (hδ : 0 < δ) (a : Config n) (ξ : DualConfig n) :
    dcpGen lam D α γ β δ (fun a' => dualityFun α γ β δ a' ξ) a =
      dualGen lam D α γ β δ (dualityFun α γ β δ a) ξ := by
  obtain ⟨l, b, r⟩ := ξ
  simp only [dcpGen, dualGen, duality_weight, cp_scale, ssep_scale, cp_bulk_duality,
    ssep_bulk_duality]
  have hl := boundary a b 0 α γ (ne_of_gt (add_pos hα hγ))
  have hr := boundary a b (Fin.last n) δ β (ne_of_gt (add_pos hδ hβ))
  rw [add_comm δ β] at hr
  simp only [leftGen, rightGen, dualLeftGen, dualRightGen, duality_weight, occ, pow_succ]
  unfold occ at hl hr
  linear_combination
    ((γ / (α + γ)) ^ l * (β / (β + δ)) ^ r) * hl +
    ((γ / (α + γ)) ^ l * (β / (β + δ)) ^ r) * hr

private lemma occ_zero_or_one (a : Config n) (x : Fin (n + 1)) :
    occ a x = 0 ∨ occ a x = 1 := by
  unfold occ
  generalize a x = j
  fin_cases j <;> norm_num

private lemma occ_nonneg (a : Config n) (x : Fin (n + 1)) : 0 ≤ occ a x := by
  unfold occ
  positivity

private lemma vacancy_nonneg (a : Config n) (x : Fin (n + 1)) : 0 ≤ 1 - occ a x := by
  rcases occ_zero_or_one a x with h | h <;> simp [h]

private lemma cp_rate_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (a : Config n) (x : Fin (n + 1)) :
    0 ≤ cpFlipRate lam a x := by
  unfold cpFlipRate
  refine add_nonneg (occ_nonneg a x)
    (mul_nonneg (mul_nonneg hlam (vacancy_nonneg a x)) (sum_nonneg fun y _ => ?_))
  split_ifs
  · exact occ_nonneg a y
  · exact le_rfl

private lemma flip_ne_self (a : Config n) (x : Fin (n + 1)) : flip a x ≠ a := by
  intro h
  have hx := congrFun h x
  simp only [flip, Function.update_self] at hx
  generalize a x = j at hx
  fin_cases j <;> contradiction

private lemma move_rate_nonneg {D : ℝ} (hD : 0 ≤ D) (a : Config n) (x y : Fin (n + 1)) :
    0 ≤ D * (occ a x * (1 - occ a y)) :=
  mul_nonneg hD (mul_nonneg (occ_nonneg a x) (vacancy_nonneg a y))

private lemma reservoir_nonneg {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (a : Config n) (x : Fin (n + 1)) :
    0 ≤ u * (1 - occ a x) + v * occ a x :=
  add_nonneg (mul_nonneg hu (vacancy_nonneg a x)) (mul_nonneg hv (occ_nonneg a x))

private lemma reservoir_pos {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (a : Config n) (x : Fin (n + 1)) :
    0 < u * (1 - occ a x) + v * occ a x := by
  rcases occ_zero_or_one a x with h | h <;> simpa [h]

private lemma open_flip_rate_ge (lam D α γ β δ : ℝ) (hlam : 0 ≤ lam) (hD : 0 ≤ D)
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hβ : 0 ≤ β) (hδ : 0 ≤ δ)
    (a : Config n) (z : Fin (n + 1)) :
    cpFlipRate lam a z +
      (if z = 0 then α * (1 - occ a 0) + γ * occ a 0 else 0) ≤
      dcpRateMatrix n lam D α γ β δ a (flip a z) := by
  classical
  simp only [dcpRateMatrix, ite_eq_right (flip_ne_self a z), dcpJumpRate]
  have hr : ∀ x : Fin (n + 1), 0 ≤
      (if x = Fin.last n then δ * (1 - occ a (Fin.last n)) + β * occ a (Fin.last n)
       else 0) := fun x => by
    split_ifs
    · exact reservoir_nonneg hδ hβ a _
    · exact le_rfl
  have hleft : ∀ x : Fin (n + 1), 0 ≤
      (if x = 0 then α * (1 - occ a 0) + γ * occ a 0 else 0) := fun x => by
    split_ifs
    · exact reservoir_nonneg hα hγ a _
    · exact le_rfl
  refine le_trans (le_add_of_nonneg_right (hr z)) ?_
  refine le_trans ?_ (le_add_of_nonneg_right ?_ : (_ + _) ≤ _)
  · refine le_trans ?_ (le_add_of_nonneg_right ?_)
    · refine le_trans ?_ (single_le_sum (a := z) ?_ (mem_univ z))
      · rw [ite_eq_left rfl]
      · intro x _
        by_cases hx : flip a z = flip a x
        · rw [ite_eq_left hx]
          exact add_nonneg (add_nonneg (cp_rate_nonneg hlam a x) (hleft x)) (hr x)
        · simp [hx]
    · exact sum_nonneg fun x _ => sum_nonneg fun y _ => by
        split_ifs
        · exact move_rate_nonneg hD a x y
        · exact le_rfl
  · exact sum_nonneg fun x _ => sum_nonneg fun y _ => by
      split_ifs
      · exact move_rate_nonneg hD a y x
      · exact le_rfl

private lemma open_no_absorbing (lam D α γ β δ : ℝ) (hlam : 0 ≤ lam) (hD : 0 ≤ D)
    (hα : 0 < α) (hγ : 0 < γ) (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (a : Config n) :
    ∃ a' : Config n, a' ≠ a ∧ 0 < dcpRateMatrix n lam D α γ β δ a a' := by
  refine ⟨flip a 0, flip_ne_self a 0, ?_⟩
  apply lt_of_lt_of_le _ (open_flip_rate_ge lam D α γ β δ hlam hD hα.le hγ.le hβ hδ a 0)
  have hp := add_pos_of_nonneg_of_pos (cp_rate_nonneg hlam a 0) (reservoir_pos hα hγ a 0)
  simpa only [ite_true] using hp

private lemma empty_jump (lam D α γ β δ : ℝ) (ξ ξ' : DualConfig n)
    (h : ∀ x, ξ.2.1 x = 0) : dualJumpRate n lam D α γ β δ ξ ξ' = 0 := by
  have ho (x : Fin (n + 1)) : occ ξ.2.1 x = 0 := by simp [occ, h x]
  have hc (x : Fin (n + 1)) : cpFlipRate lam ξ.2.1 x = 0 := by
    unfold cpFlipRate
    simp only [ho, sub_zero, mul_one, ite_self, sum_const_zero, mul_zero, add_zero]
  simp only [dualJumpRate, hc, ho, zero_mul, mul_zero, ite_self, sum_const_zero, add_zero]

private lemma empty_row (lam D α γ β δ : ℝ) (ξ ξ' : DualConfig n)
    (h : ∀ x, ξ.2.1 x = 0) : dualRateMatrix n lam D α γ β δ ξ ξ' = 0 := by
  simp [dualRateMatrix, empty_jump lam D α γ β δ ξ _ h]

private lemma dual_many_stationary (lam D α γ β δ : ℝ) :
    ¬∃! π : DualConfig n → ℝ, IsDualStationaryLaw n (dualRateMatrix n lam D α γ β δ) π := by
  classical
  let ξ (j : ℕ) : DualConfig n := (j, fun _ => 0, 0)
  let p (j : ℕ) (s : DualConfig n) : ℝ := if s = ξ j then 1 else 0
  have hp (j : ℕ) : IsDualStationaryLaw n (dualRateMatrix n lam D α γ β δ) (p j) := by
    refine ⟨fun s => by simp [p]; split_ifs <;> norm_num, ?_, fun s => ?_⟩
    · rw [tsum_eq_single (ξ j)]
      · simp [p]
      · intro s hs
        simp [p, hs]
    · have hzero (z : DualConfig n) : p j z * dualRateMatrix n lam D α γ β δ z s = 0 := by
        by_cases h : z = ξ j
        · subst z
          rw [empty_row lam D α γ β δ _ _ (fun _ => rfl), mul_zero]
        · simp [p, h]
      simp only [hzero, tsum_zero]
  rintro ⟨π, -, hπ⟩
  have he := congrFun ((hπ (p 0) (hp 0)).trans (hπ (p 1) (hp 1)).symm) (ξ 0)
  have hne : ξ 0 ≠ ξ 1 := fun hh => Nat.zero_ne_one (congrArg Prod.fst hh)
  norm_num [p, hne] at he

private def Reaches {S : Type*} [Fintype S] [DecidableEq S]
    (Q : Matrix S S ℝ) (i j : S) : Prop :=
  ∀ t : ℝ, 0 < t → 0 < ctmcTransition Q t i j

private lemma reaches_of_rate {S : Type*} [Fintype S] [DecidableEq S]
    {Q : Matrix S S ℝ} (hQ : IsRateMatrix Q) (i j : S) (h : i = j ∨ 0 < Q i j) :
    Reaches Q i j := by
  intro t ht
  obtain ⟨c, -, hc⟩ := hQ.exists_add_smul_one_nonneg
  rw [ctmcTransition_eq_exp_smul_uniformized Q c t, Matrix.smul_apply, smul_eq_mul]
  apply mul_pos (Real.exp_pos _)
  refine lt_of_lt_of_le ?_ (one_add_le_ctmcTransition_of_nonneg hc ht.le i j)
  by_cases hij : i = j
  · subst j
    rw [Matrix.one_apply_eq]
    exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg ht.le (hc i i))
  · have hq := h.resolve_left hij
    simpa [Matrix.one_apply_ne hij] using mul_pos ht hq

private lemma reaches_trans {S : Type*} [Fintype S] [DecidableEq S]
    {Q : Matrix S S ℝ} (hQ : IsRateMatrix Q) {i j k : S}
    (hij : Reaches Q i j) (hjk : Reaches Q j k) : Reaches Q i k := by
  intro t ht
  have hh : 0 < t / 2 := by positivity
  rw [show t = t / 2 + t / 2 by ring, ctmcTransition_add, Matrix.mul_apply]
  exact lt_of_lt_of_le (mul_pos (hij _ hh) (hjk _ hh))
    (single_le_sum (fun x _ => mul_nonneg (hQ.ctmcTransition_nonneg hh.le i x)
      (hQ.ctmcTransition_nonneg hh.le x k)) (mem_univ j))

private lemma update_sites {S : Type*} [Fintype S] [DecidableEq S] {Q : Matrix S S ℝ}
    (hQ : IsRateMatrix Q) (bulk : S → Config n) (a : S)
    (f : Fin (n + 1) → Fin 2 → Fin 2)
    (h : ∀ s : S, ∀ x : Fin (n + 1), ∃ s',
      Reaches Q s s' ∧ bulk s' = Function.update (bulk s) x (f x (bulk s x))) :
    ∃ s', Reaches Q a s' ∧ bulk s' = fun x => f x (bulk a x) := by
  classical
  have hs (sites : Finset (Fin (n + 1))) :
      ∃ s', Reaches Q a s' ∧
        ∀ x, bulk s' x = if x ∈ sites then f x (bulk a x) else bulk a x := by
    induction sites using Finset.induction_on with
    | empty => exact ⟨a, reaches_of_rate hQ _ _ (Or.inl rfl), by simp⟩
    | @insert x sites hx ih =>
      obtain ⟨s, has, hb⟩ := ih
      obtain ⟨s', hss', hh⟩ := h s x
      refine ⟨s', reaches_trans hQ has hss', ?_⟩
      intro y
      rw [hh]
      by_cases he : y = x
      · subst y
        simp [hb x, hx]
      · rw [Function.update_of_ne he, hb y]
        simp [he]
  obtain ⟨s', hreach, hb⟩ := hs univ
  exact ⟨s', hreach, funext fun x => by simpa using hb x⟩

private lemma bit (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

private lemma flip_eq_update (a : Config n) (x : Fin (n + 1)) {b : Fin 2}
    (h : a x ≠ b) : flip a x = Function.update a x b := by
  unfold flip
  congr 1
  rcases bit (a x) with ha | ha <;> rcases bit b with hb | hb <;>
    simp_all

private lemma recovery_pos {lam : ℝ} (a : Config n)
    (x : Fin (n + 1)) (h : a x = 1) : 0 < cpFlipRate lam a x := by
  norm_num [cpFlipRate, occ, h]

private lemma infection_pos {lam : ℝ} (hlam : 0 < lam) (a : Config n)
    (x y : Fin (n + 1)) (hx : a x = 0) (hy : a y = 1) (h : y.val + 1 = x.val) :
    0 < cpFlipRate lam a x := by
  have hp : 0 < ∑ z, if z.val + 1 = x.val ∨ x.val + 1 = z.val then occ a z else 0 := by
    refine lt_of_lt_of_le ?_ (single_le_sum (a := y) (fun z _ => ?_) (mem_univ y))
    · simp [h, occ, hy]
    · split_ifs
      · exact occ_nonneg a z
      · exact le_rfl
  simpa [cpFlipRate, occ, hx] using mul_pos hlam hp

private lemma open_reaches
    {lam D α γ β δ : ℝ} (hlam : 0 < lam) (hD : 0 ≤ D)
    (hα : 0 < α) (hγ : 0 < γ) (hβ : 0 ≤ β) (hδ : 0 ≤ δ)
    (hQ : IsRateMatrix (dcpRateMatrix n lam D α γ β δ)) (a b : Config n) :
    Reaches (dcpRateMatrix n lam D α γ β δ) a b := by
  let Q := dcpRateMatrix n lam D α γ β δ
  change Reaches Q a b
  have hflip (s : Config n) (x : Fin (n + 1)) :
      x = 0 ∨ 0 < cpFlipRate lam s x → Reaches Q s (flip s x) := by
    intro h
    apply reaches_of_rate hQ _ _ ∘ Or.inr
    apply lt_of_lt_of_le _ (open_flip_rate_ge lam D α γ β δ hlam.le hD hα.le hγ.le hβ hδ s x)
    rcases h with rfl | hp
    · exact add_pos_of_nonneg_of_pos (cp_rate_nonneg hlam.le s 0) (reservoir_pos hα hγ s 0)
    · apply add_pos_of_pos_of_nonneg hp
      split_ifs
      · exact reservoir_nonneg hα.le hγ.le s 0
      · exact le_rfl
  have fill (k : ℕ) (hk : k ≤ n + 1) :
      ∃ s : Config n, Reaches Q a s ∧ ∀ x : Fin (n + 1), x.val < k → s x = 1 := by
    induction k with
    | zero => exact ⟨a, reaches_of_rate hQ _ _ (Or.inl rfl), by simp⟩
    | succ k ih =>
      obtain ⟨s, hs, hs'⟩ := ih (by omega)
      let x : Fin (n + 1) := ⟨k, by omega⟩
      rcases bit (s x) with hx | hx
      · have hf : Reaches Q s (flip s x) := by
          apply hflip
          by_cases hk0 : k = 0
          · exact Or.inl (Fin.ext hk0)
          · let y : Fin (n + 1) := ⟨k - 1, by omega⟩
            have hy : s y = 1 := hs' y (by dsimp [y]; omega)
            exact Or.inr (infection_pos hlam s x y hx hy (by dsimp [x, y]; omega))
        refine ⟨flip s x, reaches_trans hQ hs hf, fun z hz => ?_⟩
        by_cases he : z = x
        · subst z
          simp [flip, hx]
        · rw [flip_of_ne s he]
          have hv : z.val ≠ k := fun h => he (Fin.ext h)
          exact hs' z (by omega)
      · refine ⟨s, hs, fun z hz => ?_⟩
        by_cases he : z.val = k
        · simpa only [show z = x from Fin.ext he] using hx
        · exact hs' z (by omega)
  obtain ⟨s, hs, hfull⟩ := fill (n + 1) le_rfl
  obtain ⟨s', hss', hb⟩ := update_sites (n := n) hQ id s (fun x c => min (b x) c) (by
    intro u x
    by_cases he : u x = min (b x) (u x)
    · exact ⟨u, reaches_of_rate hQ _ _ (Or.inl rfl), by simp [← he]⟩
    · have hocc : u x = 1 := (bit (u x)).resolve_left (fun h => he (by simp [h]))
      exact ⟨flip u x, hflip u x (Or.inr (recovery_pos (lam := lam) u x hocc)),
        flip_eq_update u x he⟩)
  have he : s' = b := funext fun x => by
    have hbx : b x ≤ (1 : Fin 2) := by rcases bit (b x) with h | h <;> simp [h]
    simpa [hfull x x.isLt, min_eq_left hbx] using congrFun hb x
  simpa [he] using reaches_trans hQ hs hss'

private lemma transition_power {S : Type*} [Fintype S] [DecidableEq S]
    (Q : Matrix S S ℝ) (k : ℕ) :
    ctmcTransition Q (k : ℝ) = ctmcTransition Q 1 ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.cast_succ, ctmcTransition_add, ih, pow_succ]

private lemma stationary_limit {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    {Q : Matrix S S ℝ} (hQ : IsRateMatrix Q) (hpos : ∀ i j, Reaches Q i j) :
    ∃ π : S → ℝ, ((∀ j, 0 ≤ π j) ∧ (∑ j, π j = 1) ∧ π ᵥ* Q = 0) ∧
      (∀ i j, Tendsto (fun t : ℝ≥0 => ctmcTransition Q (t : ℝ) i j) atTop (𝓝 (π j))) ∧
      (∀ ρ : S → ℝ, (∑ j, ρ j = 1) → ρ ᵥ* Q = 0 → ρ = π) := by
  classical
  let P := ctmcTransition Q 1
  have hP := hQ.ctmcTransition_mem_rowStochastic (t := 1) zero_le_one
  have hprim : P.IsPrimitive := ⟨hQ.ctmcTransition_nonneg zero_le_one, 1, by decide,
    fun i j => by simpa only [pow_one] using hpos i j 1 one_pos⟩
  obtain ⟨π, hπ0, hπ1, hπp⟩ :=
    MathlibExt.Probability.FiniteMarkovChainConvergence.exists_stationary hP
  have uniq (ρ : S → ℝ) : (∑ j, ρ j = 1) → ρ ᵥ* P = ρ → π = ρ :=
    MathlibExt.Probability.FiniteMarkovChainConvergence.stationary_unique hP hprim hπ0 hπ1 hπp
  have hπt (t : ℝ) (ht : 0 ≤ t) : π ᵥ* ctmcTransition Q t = π := by
    apply Eq.symm
    apply uniq
    · simp only [Matrix.vecMul, dotProduct]
      rw [sum_comm]
      simp only [← mul_sum, hQ.sum_ctmcTransition, mul_one, hπ1]
    · rw [Matrix.vecMul_vecMul, ← ctmcTransition_add, add_comm t 1, ctmcTransition_add,
        ← Matrix.vecMul_vecMul, hπp]
  have hπq : π ᵥ* Q = 0 := by
    apply (vecMul_eq_zero_iff_forall_vecMul_ctmcTransition π Q).2
    intro t
    by_cases ht : 0 ≤ t
    · exact hπt t ht
    · have he := congrArg (fun v => v ᵥ* ctmcTransition Q t) (hπt (-t) (by linarith))
      rwa [Matrix.vecMul_vecMul, ← ctmcTransition_add, neg_add_cancel, ctmcTransition_zero,
        Matrix.vecMul_one, eq_comm] at he
  refine ⟨π, ⟨hπ0, hπ1, hπq⟩, ?_, ?_⟩
  · intro i j
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hn (z : S) : ∀ᶠ k : ℕ in atTop, dist ((P ^ k) z j) (π j) < ε / 2 :=
      Metric.tendsto_nhds.mp
        (MathlibExt.Probability.FiniteMarkovChainConvergence.tendsto_pow_apply
          hP hprim hπ0 hπ1 hπp z j) _ (by positivity)
    have hforall := Filter.eventually_all.mpr hn
    obtain ⟨k, hk⟩ := hforall.exists
    filter_upwards [eventually_ge_atTop (k : ℝ≥0)] with t ht
    have hs : 0 ≤ (t : ℝ) - k := by exact sub_nonneg.mpr (by exact_mod_cast ht)
    have he : ctmcTransition Q (t : ℝ) =
        ctmcTransition Q ((t : ℝ) - k) * P ^ k := by
      rw [← transition_power, ← ctmcTransition_add, sub_add_cancel]
    rw [he, Real.dist_eq, Matrix.mul_apply]
    set r := ctmcTransition Q ((t : ℝ) - k) i
    have hsum : ∑ z, r z = 1 := hQ.sum_ctmcTransition _ _
    have hr (z : S) : 0 ≤ r z := hQ.ctmcTransition_nonneg hs i z
    have he' : (∑ z, r z * (P ^ k) z j) - π j = ∑ z, r z * ((P ^ k) z j - π j) := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, hsum, one_mul]
    change |(∑ z, r z * (P ^ k) z j) - π j| < ε
    rw [he']
    refine lt_of_le_of_lt ((abs_sum_le_sum_abs _ _).trans ?_) (half_lt_self hε)
    calc ∑ z, |r z * ((P ^ k) z j - π j)| ≤ ∑ z, r z * (ε / 2) := by
          refine sum_le_sum fun z _ => ?_
          rw [abs_mul, abs_of_nonneg (hr z)]
          exact mul_le_mul_of_nonneg_left (by simpa only [Real.dist_eq] using (hk z).le) (hr z)
      _ = ε / 2 := by rw [← sum_mul, hsum, one_mul]
  · intro ρ hρ hρQ
    exact (uniq ρ hρ ((vecMul_eq_zero_iff_forall_vecMul_ctmcTransition ρ Q).1 hρQ 1)).symm

private lemma ae_jump_supported {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] {Q : Matrix S S ℝ} (hQ : IsRateMatrix Q) :
    ∀ᵐ ω ∂ctmcInputMeasure hQ, ∀ k s, ctmcJumpMatrix Q s ((ω k).1 s) ≠ 0 := by
  classical
  rw [ae_all_iff]
  intro k
  rw [ae_all_iff]
  intro s
  rw [ae_iff]
  have he : {ω : ℕ → (S → S) × ℝ | ¬ctmcJumpMatrix Q s ((ω k).1 s) ≠ 0} =
      ⋃ j : {j // ctmcJumpMatrix Q s j = 0}, {ω | (ω k).1 s = j.1} := by
    ext ω
    simp
  rw [he, measure_iUnion_null_iff]
  intro j
  have hm : MeasurableSet {a : (S → S) × ℝ | a.1 s = j.1} :=
    measurableSet_eq_fun ((measurable_pi_apply s).comp measurable_fst) measurable_const
  change ctmcInputMeasure hQ ((fun ω => ω k) ⁻¹' {a | a.1 s = j.1}) = 0
  rw [← Measure.map_apply (measurable_pi_apply k) hm]
  simp only [ctmcInputMeasure, Measure.infinitePi_map_eval, ctmcStepMeasure_apply_eq,
    IsRateMatrix.ctmcJumpPMF, PMF.ofFintype_apply, j.2, ENNReal.ofReal_zero]

private lemma jump_time_at_count {S : Type*} {Q : Matrix S S ℝ}
    {i : S} {ω : ℕ → (S → S) × ℝ}
    (h : Tendsto (ctmcJumpTime Q i ω) atTop (𝓝 ∞)) (t : ℝ≥0) :
    ∃ k, (t : ℝ≥0∞) < ctmcJumpTime Q i ω (k + 1) := by
  have he := h.eventually (Ioi_mem_nhds (show (t : ℝ≥0∞) < ∞ from ENNReal.coe_lt_top))
  obtain ⟨k, hk⟩ := he.exists
  exact ⟨k, lt_of_lt_of_le hk (ctmcJumpTime_mono i ω (Nat.le_succ _))⟩

private lemma mul_bound {a b : ℝ} (ha : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    a * b ≤ 1 :=
  (mul_le_mul_of_nonneg_right ha hb).trans (by simpa only [one_mul] using hb')

section WeightedPath

-- A jump contributes one factor to the path weight. The holding times retain their original law.

variable {S : Type*}
variable {Q : Matrix S S ℝ}

private abbrev Steps (S : Type*) := ℕ → (S → S) × ℝ

private def jumpWeight (w : S → S → ℝ) (i : S) (ω : Steps S) (k : ℕ) : ℝ :=
  ∏ m ∈ range k, w (ctmcJumpChain i ω m) (ctmcJumpChain i ω (m + 1))

private def atEpoch (Q : Matrix S S ℝ) (i : S) (ω : Steps S)
    (t : ℝ≥0) (k : ℕ) : Prop :=
  ctmcJumpTime Q i ω k ≤ t ∧ (t : ℝ≥0∞) < ctmcJumpTime Q i ω (k + 1)

private lemma atEpoch_unique {i : S} {ω : Steps S} {t : ℝ≥0} {k l : ℕ}
    (hk : atEpoch Q i ω t k) (hl : atEpoch Q i ω t l) : k = l := by
  have hle (j j' : ℕ) (hj : atEpoch Q i ω t j) (hj' : atEpoch Q i ω t j') :
      j' ≤ j := by
    by_contra! h
    exact (hj.2.trans_le (ctmcJumpTime_mono i ω (Nat.succ_le_of_lt h))).not_ge hj'.1
  exact (hle l k hl hk).antisymm (hle k l hk hl)

open Classical in
private noncomputable def weightedPath (Q : Matrix S S ℝ) (w : S → S → ℝ) (f : S → ℝ)
    (i : S) (ω : Steps S) (t : ℝ≥0) : ℝ :=
  ∑' k, if atEpoch Q i ω t k then jumpWeight w i ω k * f (ctmcJumpChain i ω k) else 0

private lemma weightedPath_at (w : S → S → ℝ) (f : S → ℝ)
    {i : S} {ω : Steps S} {t : ℝ≥0} {k : ℕ} (hk : atEpoch Q i ω t k) :
    weightedPath Q w f i ω t = jumpWeight w i ω k * f (ctmcJumpChain i ω k) := by
  classical
  unfold weightedPath
  rw [tsum_eq_single k]
  · rw [ite_eq_left hk]
  · intro l hl
    rw [ite_eq_right fun h => hl (atEpoch_unique h hk)]

private lemma weightedPath_no_epoch (w : S → S → ℝ) (f : S → ℝ)
    {i : S} {ω : Steps S} {t : ℝ≥0} (h : ∀ k, ¬atEpoch Q i ω t k) :
    weightedPath Q w f i ω t = 0 := by
  simp [weightedPath, h]

private lemma weightedPath_bounds (w : S → S → ℝ) (f : S → ℝ)
    (hw : ∀ i j, w i j ∈ Set.Icc 0 1) (hf : ∀ i, f i ∈ Set.Icc 0 1)
    (i : S) (ω : Steps S) (t : ℝ≥0) : weightedPath Q w f i ω t ∈ Set.Icc 0 1 := by
  by_cases he : ∃ k, atEpoch Q i ω t k
  · obtain ⟨k, hk⟩ := he
    rw [weightedPath_at w f hk]
    have h0 : 0 ≤ jumpWeight w i ω k :=
      prod_nonneg fun m _ => (hw _ _).1
    have h1 : jumpWeight w i ω k ≤ 1 :=
      prod_le_one₀ (fun m _ => (hw _ _).1) (fun m _ => (hw _ _).2)
    exact ⟨mul_nonneg h0 (hf _).1, mul_bound h1 (hf _).1 (hf _).2⟩
  · rw [weightedPath_no_epoch w f (not_exists.mp he)]
    exact ⟨le_rfl, zero_le_one⟩

variable [MeasurableSpace S] [DiscreteMeasurableSpace S]

private lemma weightedPath_measurable [Finite S] (w : S → S → ℝ) (f : S → ℝ) (i : S) :
    Measurable fun p : Steps S × ℝ≥0 => weightedPath Q w f i p.1 p.2 := by
  classical
  unfold weightedPath
  apply Measurable.tsum
  intro k
  have ht : Measurable fun p : Steps S × ℝ≥0 => (p.2 : ℝ≥0∞) :=
    ENNReal.continuous_coe.measurable.comp measurable_snd
  have hT (k : ℕ) : Measurable fun p : Steps S × ℝ≥0 => ctmcJumpTime Q i p.1 k :=
    (measurable_ctmcJumpTime i k).comp measurable_fst
  have hj (k : ℕ) : Measurable fun p : Steps S × ℝ≥0 => ctmcJumpChain i p.1 k :=
    (measurable_ctmcJumpChain i k).comp measurable_fst
  have hw {j k : ℕ} : Measurable fun p : Steps S × ℝ≥0 =>
      w (ctmcJumpChain i p.1 j) (ctmcJumpChain i p.1 k) :=
    (Measurable.of_discrete : Measurable fun q : S × S => w q.1 q.2).comp
      ((hj j).prodMk (hj k))
  exact Measurable.ite ((measurableSet_le (hT k) ht).inter (measurableSet_lt ht (hT (k + 1))))
    ((Finset.measurable_prod _ fun m _ => hw (j := m) (k := m + 1)).mul
      (Measurable.of_discrete.comp (hj k))) measurable_const

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] in
private lemma atEpoch_shift {i : S} {ω : Steps S} {t : ℝ≥0}
    (h : ctmcHoldingTime Q i ω 0 ≤ (t : ℝ≥0∞)) (k : ℕ) :
    atEpoch Q i ω t (k + 1) ↔
      atEpoch Q ((ω 0).1 i) (ctmcShift 1 ω) (t - (ctmcHoldingTime Q i ω 0).toNNReal) k := by
  let u := ctmcHoldingTime Q i ω 0
  have hfin : u ≠ ∞ := ne_top_of_le_ne_top ENNReal.coe_ne_top h
  have hle : u.toNNReal ≤ t := by rwa [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hfin]
  have hadd : u + ((t - u.toNNReal : ℝ≥0) : ℝ≥0∞) = t := by
    nth_rw 1 [← ENNReal.coe_toNNReal hfin]
    rw [← ENNReal.coe_add, add_tsub_cancel_of_le hle]
  have htime (m : ℕ) : ctmcJumpTime Q i ω (m + 1) =
      u + ctmcJumpTime Q ((ω 0).1 i) (ctmcShift 1 ω) m := by
    rw [add_comm m 1, ctmcJumpTime_add]
    simp [u, ctmcJumpTime, ctmcJumpChain]
  change _ ↔ atEpoch Q ((ω 0).1 i) (ctmcShift 1 ω) (t - u.toNNReal) k
  unfold atEpoch
  rw [htime k, htime (k + 1)]
  conv_lhs =>
    rw [← hadd]
  simp [ENNReal.add_le_add_iff_left hfin, ENNReal.add_lt_add_iff_left hfin]

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] in
private lemma weightedPath_first (w : S → S → ℝ) (f : S → ℝ)
    (i : S) (ω : Steps S) (t : ℝ≥0) :
    weightedPath Q w f i ω t =
      if (t : ℝ≥0∞) < firstHold Q i (ω 0) then f i else
        w i ((ω 0).1 i) * weightedPath Q w f ((ω 0).1 i) (ctmcShift 1 ω)
          (t - (firstHold Q i (ω 0)).toNNReal) := by
  let u := ctmcHoldingTime Q i ω 0
  change _ = if (t : ℝ≥0∞) < u then f i else
    w i ((ω 0).1 i) * weightedPath Q w f ((ω 0).1 i) (ctmcShift 1 ω) (t - u.toNNReal)
  have hT : ctmcJumpTime Q i ω 1 = u := by simp [ctmcJumpTime, u]
  split_ifs with h
  · have h0 : atEpoch Q i ω t 0 := ⟨by simp [ctmcJumpTime], by rwa [hT]⟩
    rw [weightedPath_at w f h0]
    simp [jumpWeight, ctmcJumpChain]
  · have hshift := atEpoch_shift (Q := Q) (le_of_not_gt h)
    by_cases he : ∃ k, atEpoch Q ((ω 0).1 i) (ctmcShift 1 ω) (t - u.toNNReal) k
    · obtain ⟨k, hk⟩ := he
      rw [weightedPath_at w f (hshift k |>.2 hk), weightedPath_at w f hk]
      have hc (m : ℕ) :
          ctmcJumpChain ((ω 0).1 i) (ctmcShift 1 ω) m = ctmcJumpChain i ω (1 + m) :=
        ctmcJumpChain_shift i ω 1 m
      have hw : jumpWeight w i ω (k + 1) =
          w i ((ω 0).1 i) * jumpWeight w ((ω 0).1 i) (ctmcShift 1 ω) k := by
        rw [add_comm k 1, jumpWeight, prod_range_add, jumpWeight]
        simp only [prod_range_one, ctmcJumpChain, hc, ctmcShift]
      rw [hw, hc, mul_assoc, add_comm k 1]
    · rw [weightedPath_no_epoch w f (not_exists.mp he), mul_zero]
      refine weightedPath_no_epoch w f fun k hk => ?_
      cases k with
      | zero => exact h (by simpa only [hT] using hk.2)
      | succ k => exact he ⟨k, (hshift k).1 hk⟩

variable [Fintype S] [DecidableEq S]

private noncomputable def weightedMean (hQ : IsRateMatrix Q) (w : S → S → ℝ) (f : S → ℝ)
    (t : ℝ≥0) (i : S) : ℝ :=
  ∫ ω, weightedPath Q w f i ω t ∂ctmcInputMeasure hQ

private lemma weightedMean_bounds (hQ : IsRateMatrix Q) (w : S → S → ℝ) (f : S → ℝ)
    (hw : ∀ i j, w i j ∈ Set.Icc 0 1) (hf : ∀ i, f i ∈ Set.Icc 0 1)
    (t : ℝ≥0) (i : S) : weightedMean hQ w f t i ∈ Set.Icc 0 1 := by
  unfold weightedMean
  refine ⟨integral_nonneg fun ω => (weightedPath_bounds w f hw hf i ω t).1, ?_⟩
  have hm := (weightedPath_measurable (Q := Q) w f i).comp
    (measurable_id.prodMk (measurable_const (a := t)))
  have hi : Integrable (fun ω => weightedPath Q w f i ω t) (ctmcInputMeasure hQ) :=
    Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun ω => by
      have hh := weightedPath_bounds (Q := Q) w f hw hf i ω t
      simpa only [Real.norm_eq_abs, abs_of_nonneg hh.1] using hh.2)
  simpa using integral_mono hi (integrable_const 1)
    (fun ω => (weightedPath_bounds (Q := Q) w f hw hf i ω t).2)

private noncomputable def renewalIntegrand (Q : Matrix S S ℝ) (w : S → S → ℝ) (f : S → ℝ)
    (g : ℝ≥0 → S → ℝ) (i : S) (t : ℝ≥0) (a : (S → S) × ℝ) : ℝ :=
  if (t : ℝ≥0∞) < firstHold Q i a then f i
  else w i (a.1 i) * g (t - (firstHold Q i a).toNNReal) (a.1 i)

private lemma weightedMean_renewal (hQ : IsRateMatrix Q) (w : S → S → ℝ) (f : S → ℝ)
    (hw : ∀ i j, w i j ∈ Set.Icc 0 1) (hf : ∀ i, f i ∈ Set.Icc 0 1)
    (t : ℝ≥0) (i : S) :
    weightedMean hQ w f t i =
      ∫ a, renewalIntegrand Q w f (weightedMean hQ w f) i t a ∂ctmcStepMeasure hQ ∧
    Integrable (renewalIntegrand Q w f (weightedMean hQ w f) i t) (ctmcStepMeasure hQ) := by
  let H (p : ((S → S) × ℝ) × Steps S) := weightedPath Q w f i (ctmcCons p.1 p.2) t
  have hm : Measurable H :=
    (weightedPath_measurable (Q := Q) w f i).comp
      ((IsRateMatrix.measurable_ctmcCons (ι := S)).prodMk measurable_const)
  have hi : Integrable H ((ctmcStepMeasure hQ).prod (ctmcInputMeasure hQ)) :=
    Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun p => by
      have hh := weightedPath_bounds (Q := Q) w f hw hf i (ctmcCons p.1 p.2) t
      change ‖weightedPath Q w f i (ctmcCons p.1 p.2) t‖ ≤ 1
      simpa only [Real.norm_eq_abs, abs_of_nonneg hh.1] using hh.2)
  have hslice (a : (S → S) × ℝ) :
      (∫ ω, H (a, ω) ∂ctmcInputMeasure hQ) =
        renewalIntegrand Q w f (weightedMean hQ w f) i t a := by
    have hfirst (ω : Steps S) : H (a, ω) =
        if (t : ℝ≥0∞) < firstHold Q i a then f i else
          w i (a.1 i) * weightedPath Q w f (a.1 i) ω (t - (firstHold Q i a).toNNReal) := by
      change weightedPath Q w f i (ctmcCons a ω) t = _
      rw [weightedPath_first, ctmcShift_one_ctmcCons]
      rfl
    simp only [hfirst, renewalIntegrand]
    split_ifs
    · simp
    · exact integral_const_mul _ _
  refine ⟨?_, ?_⟩
  · have hm' : Measurable (fun ω : Steps S => (ω 0, ctmcShift 1 ω)) :=
      (measurable_pi_apply 0).prodMk (Measurable.of_eval fun k => measurable_pi_apply (1 + k))
    have hcons (ω : Steps S) : ctmcCons (ω 0) (ctmcShift 1 ω) = ω := by
      funext k
      cases k with
      | zero => rfl
      | succ k => simp [ctmcCons, ctmcShift, Nat.add_comm]
    have he : (fun ω => weightedPath Q w f i ω t) =
        fun ω : Steps S => H (ω 0, ctmcShift 1 ω) := by
      funext ω
      simp [H, hcons]
    unfold weightedMean
    rw [he, ← integral_map hm'.aemeasurable hm.aestronglyMeasurable,
      hQ.ctmc_map_first, integral_prod _ hi]
    exact integral_congr_ae (Eventually.of_forall hslice)
  · simpa only [hslice] using hi.integral_prod_left

private lemma weightedMean_unique (hQ : IsRateMatrix Q)
    (w : S → S → ℝ) (f : S → ℝ)
    (hw : ∀ i j, w i j ∈ Set.Icc 0 1) (hf : ∀ i, f i ∈ Set.Icc 0 1)
    (g : ℝ≥0 → S → ℝ) (hg : ∀ t i, g t i ∈ Set.Icc 0 1)
    (hG : ∀ t i, g t i = ∫ a, renewalIntegrand Q w f g i t a ∂ctmcStepMeasure hQ ∧
      Integrable (renewalIntegrand Q w f g i t) (ctmcStepMeasure hQ)) :
    ∀ t i, weightedMean hQ w f t i = g t i := by
  let C := Set.Icc (0 : ℝ) 1
  let κ := S × C
  let d (t : ℝ≥0) (x _ : κ) := (x.2 : ℝ) * (weightedMean hQ w f t x.1 - g t x.1)
  let J (x : κ) (a : (S → S) × ℝ) : κ :=
    (a.1 x.1, ⟨(x.2 : ℝ) * w x.1 (a.1 x.1),
      mul_nonneg x.2.2.1 (hw _ _).1, mul_bound x.2.2.2 (hw _ _).1 (hw _ _).2⟩)
  have hb (t : ℝ≥0) (x y : κ) : |d t x y| ≤ 1 := by
    have hm := weightedMean_bounds hQ w f hw hf t x.1
    have hdiff : |weightedMean hQ w f t x.1 - g t x.1| ≤ 1 :=
      abs_le.mpr ⟨by linarith [hm.1, (hg t x.1).2], by linarith [hm.2, (hg t x.1).1]⟩
    simp only [d, abs_mul, abs_of_nonneg x.2.2.1]
    exact mul_bound x.2.2.2 (abs_nonneg _) hdiff
  have heq (t : ℝ≥0) (x y : κ) : d t x y =
      ∫ a, (if firstHold Q x.1 a ≤ (t : ℝ≥0∞) then
        d (t - (firstHold Q x.1 a).toNNReal) (J x a) y else 0) ∂ctmcStepMeasure hQ := by
    have hM := weightedMean_renewal hQ w f hw hf t x.1
    simp only [d]
    rw [hM.1, (hG t x.1).1, ← integral_sub hM.2 (hG t x.1).2, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun a => ?_)
    simp only [renewalIntegrand, J]
    by_cases h : (t : ℝ≥0∞) < firstHold Q x.1 a
    · simp [h, h.not_ge]
    · simp only [h, ite_false, le_of_not_gt h, ite_true]
      ring
  obtain ⟨δ, hδ, hsmall⟩ := IsRateMatrix.firstHold_small hQ
  have hρ : (0 : ℝ) ≤ 1 - Real.exp (-1) := by
    have := Real.exp_le_one_iff.mpr (show (-1 : ℝ) ≤ 0 by norm_num)
    linarith
  have hρ' : 1 - Real.exp (-1) < 1 := by linarith [Real.exp_pos (-1)]
  have hz := renewal_eq_zero (ctmcStepMeasure hQ) (fun x : κ => firstHold Q x.1)
    J d hb hδ hρ hρ'
    (fun x => measurableSet_lt (IsRateMatrix.measurable_firstHold x.1) measurable_const)
    (fun x => hsmall x.1) heq
  intro t i
  let x : κ := (i, ⟨1, zero_le_one, le_rfl⟩)
  exact sub_eq_zero.mp (by simpa [d, x] using hz t x x)

private lemma step_integral_sum (hQ : IsRateMatrix Q) (i : S) (F : S → ℝ → ℝ)
    (hm : ∀ j, Measurable (F j)) (hb : ∀ j e, ‖F j e‖ ≤ 1) :
    (∫ a, F (a.1 i) a.2 ∂ctmcStepMeasure hQ) =
      ∑ j, ctmcJumpMatrix Q i j * ∫ e, F j e ∂expMeasure 1 := by
  have hprob : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hprod : Measurable (fun p : S × ℝ => F p.1 p.2) :=
    measurable_from_prod_countable_right (fun j => hm j)
  have hF : Measurable fun a : (S → S) × ℝ => F (a.1 i) a.2 :=
    hprod.comp (show Measurable (fun a : (S → S) × ℝ => (a.1 i, a.2)) from
      ((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd)
  have hi : Integrable (fun a => F (a.1 i) a.2) (ctmcStepMeasure hQ) :=
    Integrable.of_bound hF.aestronglyMeasurable 1 (Eventually.of_forall fun a => hb _ _)
  unfold ctmcStepMeasure at hi ⊢
  rw [integral_prod _ hi]
  have hmp := measurePreserving_eval (μ := fun j => (hQ.ctmcJumpPMF j).toMeasure) i
  have he := integral_map (μ := Measure.pi fun j => (hQ.ctmcJumpPMF j).toMeasure)
    (f := fun j => ∫ e, F j e ∂expMeasure 1)
    hmp.measurable.aemeasurable Measurable.of_discrete.aestronglyMeasurable
  rw [hmp.map_eq, PMF.integral_eq_sum] at he
  rw [← he]
  exact sum_congr rfl fun j _ => by
    simp [IsRateMatrix.ctmcJumpPMF, ENNReal.toReal_ofReal (hQ.ctmcJumpMatrix_nonneg i j)]

omit [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S] in
private lemma zero_diag_row (hQ : IsRateMatrix Q) {i : S} (hi : Q i i = 0) (j : S) :
    Q i j = 0 := by
  have hnn (k : S) (_ : k ∈ univ) : 0 ≤ Q i k := by
    by_cases h : i = k
    · subst k
      rw [hi]
    · exact hQ.nonneg_of_ne h
  exact (sum_eq_zero_iff_of_nonneg hnn).1 (hQ.sum_row i) j (mem_univ j)

private lemma exponential_variation (f g : ℝ → ℝ) (q t : ℝ) (hg : Continuous g)
    (hd : ∀ u, HasDerivAt f (g u - q * f u) u) :
    f t = f 0 * Real.exp (-(q * t)) +
      ∫ s in (0 : ℝ)..t, Real.exp (-(q * s)) * g (t - s) := by
  have h' (u : ℝ) : HasDerivAt (fun u => Real.exp (q * u) * f u)
      (Real.exp (q * u) * g u) u := by
    have he : HasDerivAt (fun u => Real.exp (q * u)) (Real.exp (q * u) * q) u := by
      simpa using ((hasDerivAt_id u).const_mul q).exp
    convert he.mul (hd u) using 1
    ring
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (fun u _ => h' u) ((Continuous.mul (by fun_prop) hg).intervalIntegrable _ _)
  simp only [mul_zero, Real.exp_zero, one_mul] at hI
  let integrand (u : ℝ) := Real.exp (-(q * (t - u))) * g u
  have hrefl : (∫ s in (0 : ℝ)..t, Real.exp (-(q * s)) * g (t - s)) =
      Real.exp (-(q * t)) * ∫ u in (0 : ℝ)..t, Real.exp (q * u) * g u := by
    calc _ = ∫ s in (0 : ℝ)..t, integrand (t - s) := by simp [integrand]
      _ = ∫ u in (t - t)..(t - 0), integrand u := intervalIntegral.integral_comp_sub_left _ _
      _ = _ := by
        rw [sub_self, sub_zero, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun u _ => ?_
        unfold integrand
        rw [← mul_assoc, ← Real.exp_add]
        congr 2
        ring
  rw [hrefl, hI, mul_sub, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  ring

private lemma ode_renewal (hQ : IsRateMatrix Q) (w : S → S → ℝ) (f : S → ℝ)
    (hw : ∀ i j, w i j ∈ Set.Icc 0 1) (hf : ∀ i, f i ∈ Set.Icc 0 1)
    (G : ℝ → S → ℝ) (hG : ∀ t ≥ 0, ∀ i, G t i ∈ Set.Icc 0 1)
    (hinit : ∀ i, G 0 i = f i) (hdiag : ∀ i, w i i = 1)
    (hd : ∀ t i, HasDerivAt (fun t => G t i) (∑ j, Q i j * w i j * G t j) t)
    (t : ℝ≥0) (i : S) :
    G t i = ∫ a, renewalIntegrand Q w f (fun t : ℝ≥0 => G t) i t a ∂ctmcStepMeasure hQ ∧
      Integrable (renewalIntegrand Q w f (fun t : ℝ≥0 => G t) i t) (ctmcStepMeasure hQ) := by
  have hcont (j : S) : Continuous fun s => G s j :=
    continuous_iff_continuousAt.mpr fun u => (hd u j).continuousAt
  let holding (e : ℝ) := firstHold Q i ((fun _ => i), e)
  let Φ (j : S) (e : ℝ) : ℝ := if (t : ℝ≥0∞) < holding e then f i
    else w i j * G ((t - (holding e).toNNReal : ℝ≥0) : ℝ) j
  have hΦ : renewalIntegrand Q w f (fun t : ℝ≥0 => G t) i t = fun a => Φ (a.1 i) a.2 := rfl
  have hhold : Measurable holding := (IsRateMatrix.measurable_firstHold i).comp
    (measurable_const.prodMk measurable_id)
  have hm (j : S) : Measurable (Φ j) :=
    Measurable.ite (measurableSet_lt measurable_const hhold) measurable_const
      (measurable_const.mul ((hcont j).measurable.comp
        (measurable_coe_nnreal_real.comp (measurable_const.sub
          (ENNReal.measurable_toNNReal.comp hhold)))))
  have hb (j : S) (e : ℝ) : ‖Φ j e‖ ≤ 1 := by
    unfold Φ
    split_ifs
    · rw [Real.norm_eq_abs, abs_of_nonneg (hf i).1]
      exact (hf i).2
    · have h := hG ((t - (holding e).toNNReal : ℝ≥0) : ℝ) (by positivity) j
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw i j).1 h.1)]
      exact mul_bound (hw i j).2 h.1 h.2
  have hprod : Measurable (fun p : S × ℝ => Φ p.1 p.2) :=
    measurable_from_prod_countable_right (fun j => hm j)
  have hmeas : Measurable fun a : (S → S) × ℝ => Φ (a.1 i) a.2 :=
    hprod.comp (show Measurable (fun a : (S → S) × ℝ => (a.1 i, a.2)) from
      ((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd)
  rw [hΦ]
  refine ⟨?_, Integrable.of_bound hmeas.aestronglyMeasurable 1
    (Eventually.of_forall fun a => hb _ _)⟩
  by_cases hi : Q i i = 0
  · have hz (u : ℝ) : HasDerivAt (fun t => G t i) 0 u := by
      simpa [zero_diag_row hQ hi] using hd u i
    have he : G t i = G 0 i :=
      is_const_of_deriv_eq_zero (fun u => (hz u).differentiableAt) (fun u => (hz u).deriv) t 0
    rw [he, hinit]
    simp [Φ, holding, firstHold, hi, ENNReal.coe_lt_top]
  · let q := -Q i i
    have hq : 0 < q := neg_pos.mpr ((hQ.diag_nonpos i).lt_of_ne hi)
    have hM : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
    let J (j : S) := ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (-(q * s)) * (w i j * G (t - s) j)
    have hclock (j : S) : ∫ e, Φ j e ∂expMeasure 1 =
        f i * Real.exp (-(q * t)) + q * J j := by
      refine integral_expMeasure_renewal (f := fun u => w i j * G u j) (c := f i) hq t.2
        (Integrable.of_bound (hm j).aestronglyMeasurable 1 (Eventually.of_forall (hb j)))
        (fun e he => ?_)
      have hpos : 0 < e / q := div_pos he hq
      have hhold' : holding e = ENNReal.ofReal (e / q) := by simp [holding, firstHold, hi, q]
      have hiff : ((t : ℝ≥0∞) < ENNReal.ofReal (e / q)) ↔ (t : ℝ) < e / q := by
        rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff hpos]
      simp only [Φ, hhold', hiff]
      by_cases hlt : (t : ℝ) < e / q
      · simp only [NNReal.val_eq_coe, hlt, ite_true]
      · simp only [NNReal.val_eq_coe, hlt, ite_false]
        have hnn : (e / q).toNNReal ≤ t := by
          rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hpos.le]
          exact le_of_not_gt hlt
        rw [show (ENNReal.ofReal (e / q)).toNNReal = (e / q).toNNReal from ENNReal.toNNReal_coe _,
          NNReal.coe_sub hnn, Real.coe_toNNReal _ hpos.le]
    have hk (j : S) : ctmcJumpMatrix Q i j * q = (if i = j then 0 else Q i j) := by
      by_cases hij : i = j
      · subst j
        simp [ctmcJumpMatrix, hi]
      · rw [ctmcJumpMatrix, ite_eq_right hi, ite_eq_right hij, ite_eq_right hij]
        exact div_mul_cancel₀ _ (neg_ne_zero.mpr hi)
    let g (u : ℝ) := ∑ j, (if i = j then 0 else Q i j) * (w i j * G u j)
    have hg : Continuous g :=
      continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_const.mul (hcont j))
    have hd' (u : ℝ) : HasDerivAt (fun u => G u i) (g u - q * G u i) u := by
      convert hd u i using 1
      have he (j : S) :
          (if i = j then 0 else Q i j) * (w i j * G u j) =
            Q i j * w i j * G u j - (if j = i then Q i i * G u i else 0) := by
        by_cases h : i = j
        · subst j
          simp [hdiag]
        · simp [h, Ne.symm h]
          ring
      simp only [g, he, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true, q]
      ring
    have hsplit : (∫ s in (0 : ℝ)..(t : ℝ), Real.exp (-(q * s)) * g (t - s)) =
        ∑ j, (if i = j then 0 else Q i j) * J j := by
      calc
        _ = (∫ s in (0 : ℝ)..(t : ℝ), ∑ j, (if i = j then 0 else Q i j) *
            (Real.exp (-(q * s)) * (w i j * G (t - s) j))) := by
          refine intervalIntegral.integral_congr fun s _ => ?_
          simp only [g, mul_sum]
          exact sum_congr rfl fun j _ => by ring
        _ = ∑ j, (∫ s in (0 : ℝ)..(t : ℝ), (if i = j then 0 else Q i j) *
            (Real.exp (-(q * s)) * (w i j * G (t - s) j))) := by
          apply intervalIntegral.integral_finsetSum
          intro j _
          exact (continuous_const.mul ((by fun_prop : Continuous fun s : ℝ =>
            Real.exp (-(q * s))).mul (continuous_const.mul ((hcont j).comp
              (continuous_const.sub continuous_id))))).intervalIntegrable _ _
        _ = _ := sum_congr rfl fun j _ => intervalIntegral.integral_const_mul _ _
    rw [step_integral_sum hQ i Φ hm hb]
    simp only [hclock, mul_add, sum_add_distrib, ← sum_mul, hQ.sum_ctmcJumpMatrix, one_mul]
    simp_rw [← mul_assoc, hk]
    rw [exponential_variation _ g q t hg hd', hinit, hsplit]

end WeightedPath

private lemma bulk_bounds (a b : Config n) : bulkWeight a b ∈ Set.Icc 0 1 := by
  have h (x : Fin (n + 1)) : siteWeight (a x) (b x) ∈ Set.Icc 0 1 := by
    rcases bit (a x) with ha | ha <;> rcases bit (b x) with hb | hb <;>
      norm_num [siteWeight, ha, hb]
  exact ⟨prod_nonneg fun x _ => (h x).1, prod_le_one₀ (fun x _ => (h x).1) (fun x _ => (h x).2)⟩

private lemma row_as_jumps {S : Type*} [Fintype S]
    {Q : Matrix S S ℝ} (hQ : IsRateMatrix Q) (i : S) (rate f : S → ℝ)
    (hrate : ∀ j, j ≠ i → Q i j = rate j) :
    ∑ j, Q i j * f j = ∑ j, rate j * (f j - f i) := by
  have hsum : ∑ j, Q i j * (f j - f i) = ∑ j, Q i j * f j := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hQ.sum_row i, zero_mul, sub_zero]
  rw [← hsum]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : j = i
  · simp [h]
  · rw [hrate j h]

private lemma sum_marked_rate {S : Type*} [Fintype S] [DecidableEq S] (j : S)
    (c : ℝ) (f : S → ℝ) :
    ∑ u, (if u = j then c else 0) * f u = c * f j := by
  exact sum_eq_single j (fun u _ h => by simp [h]) (by simp) |>.trans (by simp)

private lemma sum_flip_rates {S E : Type*} [Fintype S] [DecidableEq S] [Fintype E]
    (next : E → S) (c : E → ℝ) (f : S → ℝ) :
    ∑ u, (∑ x, if u = next x then c x else 0) * f u = ∑ x, c x * f (next x) := by
  simp only [sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_marked_rate (next x) (c x) f

private lemma sum_bond_rates {S : Type*} [Fintype S] [DecidableEq S]
    (next : Fin (n + 1) → Fin (n + 1) → S)
    (c : Fin (n + 1) → Fin (n + 1) → ℝ) (f : S → ℝ) :
    ∑ u, (∑ x : Fin (n + 1), ∑ y : Fin (n + 1),
        if x.val + 1 = y.val ∧ u = next x y then c x y else 0) * f u =
      ∑ x : Fin (n + 1), ∑ y : Fin (n + 1),
        if x.val + 1 = y.val then c x y * f (next x y) else 0 := by
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  by_cases h : x.val + 1 = y.val
  · simp [h]
  · simp [h]

private lemma dcp_row {lam D α γ β δ : ℝ}
    (hQ : IsRateMatrix (dcpRateMatrix n lam D α γ β δ)) (a : Config n) (f : Config n → ℝ) :
    ∑ a', dcpRateMatrix n lam D α γ β δ a a' * f a' = dcpGen lam D α γ β δ f a := by
  classical
  rw [row_as_jumps hQ a (dcpJumpRate n lam D α γ β δ a) f
    (fun j h => by simp [dcpRateMatrix, h])]
  simp only [dcpJumpRate, add_mul, sum_add_distrib, sum_bond_rates]
  rw [sum_flip_rates (flip a)]
  unfold dcpGen cpGen ssepGen leftGen rightGen
  have hleft :
      ∑ x, (if x = 0 then α * (1 - occ a 0) + γ * occ a 0 else 0) * (f (flip a x) - f a) =
        (α * (1 - occ a 0) + γ * occ a 0) * (f (flip a 0) - f a) :=
    sum_marked_rate 0 _ _
  have hright :
      ∑ x, (if x = Fin.last n then δ * (1 - occ a (Fin.last n)) + β * occ a (Fin.last n)
          else 0) * (f (flip a x) - f a) =
        (δ * (1 - occ a (Fin.last n)) + β * occ a (Fin.last n)) * (f (flip a (Fin.last n)) - f a) :=
    sum_marked_rate (Fin.last n) _ _
  simp only [add_mul, sum_add_distrib, hleft, hright, mul_sum]
  have he (x y : Fin (n + 1)) :
      (if x.val + 1 = y.val then D * (occ a x * (1 - occ a y)) * (f (move a x y) - f a) else 0) +
        (if x.val + 1 = y.val then D * (occ a y * (1 - occ a x)) * (f (move a y x) - f a) else 0) =
        D * (if x.val + 1 = y.val then
          occ a x * (1 - occ a y) * (f (move a x y) - f a) +
            occ a y * (1 - occ a x) * (f (move a y x) - f a) else 0) := by
    split_ifs <;> ring
  have hsum := sum_congr (s₁ := (univ : Finset (Fin (n + 1)))) rfl
    (fun x _ => sum_congr (s₁ := (univ : Finset (Fin (n + 1)))) rfl (fun y _ => he x y))
  simp only [sum_add_distrib] at hsum
  linear_combination hsum

private def markerWeight (L R : ℝ) (s u : DualMarker n) : ℝ :=
  if s = u then 1 else if u.2 = 1 then L else if u.2 = 2 then R else 1

private lemma markerWeight_bounds {L R : ℝ} (hL : L ∈ Set.Icc 0 1) (hR : R ∈ Set.Icc 0 1)
    (s u : DualMarker n) : markerWeight L R s u ∈ Set.Icc 0 1 := by
  unfold markerWeight
  split_ifs
  · exact ⟨zero_le_one, le_rfl⟩
  · exact hL
  · exact hR
  · exact ⟨zero_le_one, le_rfl⟩

private lemma markerWeight_bulk (L R : ℝ) (s : DualMarker n) (b : Config n) :
    markerWeight L R s (b, 0) = 1 := by
  simp [markerWeight]

private lemma markerWeight_left (L R : ℝ) (s : DualMarker n) :
    occ s.1 0 * markerWeight L R s (Function.update s.1 0 0, 1) = occ s.1 0 * L := by
  by_cases h : s = (Function.update s.1 0 0, 1)
  · have he := congrFun (congrArg Prod.fst h) 0
    simp only [Function.update_self] at he
    simp [occ, he]
  · simp [markerWeight, h]

private lemma markerWeight_right (L R : ℝ) (s : DualMarker n) :
    occ s.1 (Fin.last n) * markerWeight L R s (Function.update s.1 (Fin.last n) 0, 2) =
      occ s.1 (Fin.last n) * R := by
  by_cases h : s = (Function.update s.1 (Fin.last n) 0, 2)
  · have he := congrFun (congrArg Prod.fst h) (Fin.last n)
    simp only [Function.update_self] at he
    simp [occ, he]
  · simp [markerWeight, h]

private lemma marker_row {lam D α γ β δ : ℝ}
    (hQd : IsRateMatrix (dualMarkerRateMatrix n lam D α γ β δ)) (a : Config n) (s : DualMarker n) :
    ∑ u, dualMarkerRateMatrix n lam D α γ β δ s u *
        markerWeight (γ / (α + γ)) (β / (β + δ)) s u * bulkWeight a u.1 =
      dualGen lam D α γ β δ (dualityFun α γ β δ a) (0, s.1, 0) := by
  classical
  simp only [mul_assoc]
  rw [row_as_jumps hQd s (dualMarkerJumpRate n lam D α γ β δ s) _
    (fun j h => by simp [dualMarkerRateMatrix, h])]
  simp only [dualMarkerJumpRate, add_mul, sum_add_distrib, sum_bond_rates, sum_marked_rate]
  rw [sum_flip_rates (fun x => (flip s.1 x, 0))]
  simp only [dualGen, dualLeftGen, dualRightGen, duality_weight, pow_zero, one_mul,
    zero_add, pow_one,
    mul_one, markerWeight_bulk, cpGen, ssepGen]
  have hl := markerWeight_left (γ / (α + γ)) (β / (β + δ)) s
  have hr := markerWeight_right (γ / (α + γ)) (β / (β + δ)) s
  have hweights : markerWeight (γ / (α + γ)) (β / (β + δ)) s s = 1 := by
    simp [markerWeight]
  simp only [hweights, one_mul, mul_sum]
  have he (x y : Fin (n + 1)) :
      (if x.val + 1 = y.val then D * (occ s.1 x * (1 - occ s.1 y)) *
        (bulkWeight a (move s.1 x y) - bulkWeight a s.1) else 0) +
      (if x.val + 1 = y.val then D * (occ s.1 y * (1 - occ s.1 x)) *
        (bulkWeight a (move s.1 y x) - bulkWeight a s.1) else 0) =
      D * (if x.val + 1 = y.val then
        occ s.1 x * (1 - occ s.1 y) * (bulkWeight a (move s.1 x y) - bulkWeight a s.1) +
        occ s.1 y * (1 - occ s.1 x) * (bulkWeight a (move s.1 y x) - bulkWeight a s.1) else 0) := by
    split_ifs <;> ring
  have hsum := sum_congr (s₁ := (univ : Finset (Fin (n + 1)))) rfl
    (fun x _ => sum_congr (s₁ := (univ : Finset (Fin (n + 1)))) rfl (fun y _ => he x y))
  simp only [sum_add_distrib] at hsum
  unfold occ at *
  linear_combination hsum +
    (α + γ) * bulkWeight a (Function.update s.1 0 0) * hl +
    (β + δ) * bulkWeight a (Function.update s.1 (Fin.last n) 0) * hr

private lemma marker_left_of_jump {lam D α γ β δ : ℝ} {s u : DualMarker n}
    (hne : u ≠ s) (h : dualMarkerRateMatrix n lam D α γ β δ s u ≠ 0) (hu : u.2 = 1) :
    u.1 0 = 0 ∧ s.1 0 ≠ 0 := by
  have h₀ (b : Config n) : u ≠ (b, 0) := fun he => by
    have := (congrArg Prod.snd he).symm.trans hu
    exact (by decide : (0 : Fin 3) ≠ 1) this
  have h₂ (b : Config n) : u ≠ (b, 2) := fun he => by
    have := (congrArg Prod.snd he).symm.trans hu
    exact (by decide : (2 : Fin 3) ≠ 1) this
  have he : u = (Function.update s.1 0 0, 1) := by
    by_contra hn
    apply h
    simp [dualMarkerRateMatrix, hne, dualMarkerJumpRate, h₀, h₂, hn]
  have ho : s.1 0 ≠ 0 := by
    intro hs
    apply h
    rw [dualMarkerRateMatrix, ite_eq_right hne]
    simp [dualMarkerJumpRate, h₀, h₂, occ, hs]
  exact ⟨by simp [he], ho⟩

private lemma marker_right_of_jump {lam D α γ β δ : ℝ} {s u : DualMarker n}
    (hne : u ≠ s) (h : dualMarkerRateMatrix n lam D α γ β δ s u ≠ 0) (hu : u.2 = 2) :
    u.1 (Fin.last n) = 0 ∧ s.1 (Fin.last n) ≠ 0 := by
  have h₀ (b : Config n) : u ≠ (b, 0) := fun he => by
    have := (congrArg Prod.snd he).symm.trans hu
    exact (by decide : (0 : Fin 3) ≠ 2) this
  have h₁ (b : Config n) : u ≠ (b, 1) := fun he => by
    have := (congrArg Prod.snd he).symm.trans hu
    exact (by decide : (1 : Fin 3) ≠ 2) this
  have he : u = (Function.update s.1 (Fin.last n) 0, 2) := by
    by_contra hn
    apply h
    simp [dualMarkerRateMatrix, hne, dualMarkerJumpRate, h₀, h₁, hn]
  have ho : s.1 (Fin.last n) ≠ 0 := by
    intro hs
    apply h
    rw [dualMarkerRateMatrix, ite_eq_right hne]
    simp [dualMarkerJumpRate, h₀, h₁, occ, hs]
  exact ⟨by simp [he], ho⟩

private lemma marker_offDiag_supported {lam D α γ β δ : ℝ} {s u : DualMarker n}
    (hne : s ≠ u) (h : ctmcJumpMatrix (dualMarkerRateMatrix n lam D α γ β δ) s u ≠ 0) :
    dualMarkerRateMatrix n lam D α γ β δ s u ≠ 0 := by
  intro hz
  apply h
  simp [ctmcJumpMatrix, hne, hz]

-- An absorption empties its boundary site. Another absorption at that site requires a bulk move
-- or infection, which resets the marker to zero.
private lemma marker_weight_on_chain {lam D α γ β δ L R : ℝ} {b : Config n}
    {ω : Steps (DualMarker n)}
    (hstep : ∀ k s, ctmcJumpMatrix (dualMarkerRateMatrix n lam D α γ β δ) s ((ω k).1 s) ≠ 0)
    (k : ℕ) :
    let s := ctmcJumpChain (b, 0) ω k
    let u := ctmcJumpChain (b, 0) ω (k + 1)
    markerWeight L R s u =
      (if s.2 ≠ 1 ∧ u.2 = 1 then L else 1) * (if s.2 ≠ 2 ∧ u.2 = 2 then R else 1) := by
  let s (k : ℕ) := ctmcJumpChain (b, (0 : Fin 3)) ω k
  have hn (k : ℕ) (h : s k ≠ s (k + 1)) :
      dualMarkerRateMatrix n lam D α γ β δ (s k) (s (k + 1)) ≠ 0 :=
    marker_offDiag_supported h (hstep k (s k))
  have hvalid (k : ℕ) :
      ((s k).2 = 1 → (s k).1 0 = 0) ∧ ((s k).2 = 2 → (s k).1 (Fin.last n) = 0) := by
    induction k with
    | zero => norm_num [s, ctmcJumpChain]
    | succ k ih =>
      by_cases h : s k = s (k + 1)
      · rw [← h]
        exact ih
      · exact ⟨fun h₁ => (marker_left_of_jump (Ne.symm h) (hn k h) h₁).1,
          fun h₂ => (marker_right_of_jump (Ne.symm h) (hn k h) h₂).1⟩
  change markerWeight L R (s k) (s (k + 1)) =
    (if (s k).2 ≠ 1 ∧ (s (k + 1)).2 = 1 then L else 1) *
      (if (s k).2 ≠ 2 ∧ (s (k + 1)).2 = 2 then R else 1)
  by_cases h : s k = s (k + 1)
  · rw [← h]
    simp [markerWeight]
  · by_cases h₁ : (s (k + 1)).2 = 1
    · have hs : (s k).2 ≠ 1 := fun he =>
        (marker_left_of_jump (Ne.symm h) (hn k h) h₁).2 ((hvalid k).1 he)
      simp [markerWeight, h, h₁, hs]
    · by_cases h₂ : (s (k + 1)).2 = 2
      · have hs : (s k).2 ≠ 2 := fun he =>
          (marker_right_of_jump (Ne.symm h) (hn k h) h₂).2 ((hvalid k).2 he)
        simp [markerWeight, h, h₂, hs]
      · simp [markerWeight, h, h₁, h₂]

private lemma power_card_filter {E : Type*} (s : Finset E) (p : E → Prop) [DecidablePred p]
    (r : ℝ) : ∏ x ∈ s, (if p x then r else 1) = r ^ (s.filter p).card := by
  rw [← prod_filter, prod_const]

private lemma dual_weightedPath {lam D α γ β δ : ℝ}
    (hQd : IsRateMatrix (dualMarkerRateMatrix n lam D α γ β δ))
    (a : Config n) (l : ℕ) (b : Config n) (r : ℕ) (t : ℝ≥0) :
    let Q := dualMarkerRateMatrix n lam D α γ β δ
    let L := γ / (α + γ)
    let R := β / (β + δ)
    ∀ᵐ ω ∂ctmcInputMeasure hQd,
      dualityFun α γ β δ a (dualPath n Q (l, b, r) ω t) =
      (L ^ l * R ^ r) * weightedPath Q (markerWeight L R) (fun s => bulkWeight a s.1)
        (b, 0) ω t := by
  dsimp only
  let Q := dualMarkerRateMatrix n lam D α γ β δ
  let L := γ / (α + γ)
  let R := β / (β + δ)
  let w := markerWeight (n := n) L R
  let i : DualMarker n := (b, 0)
  filter_upwards [ae_jump_supported hQd, hQd.ae_tendsto_ctmcJumpTime i] with ω hstep htime
  have hex := jump_time_at_count htime t
  let k := Nat.find hex
  have h₁ : ctmcJumpTime Q i ω k ≤ t := by
    cases he : k with
    | zero => simp [ctmcJumpTime]
    | succ m => exact le_of_not_gt (Nat.find_min hex (by omega : m < Nat.find hex))
  have hk : atEpoch Q i ω t k := ⟨h₁, Nat.find_spec hex⟩
  have hp : ctmcPath Q i ω t = ctmcJumpChain i ω k := ctmcPath_eq_of_mem i ω hk.1 hk.2
  have hepoch : dualEpoch n Q b ω t = k := by
    unfold dualEpoch
    rw [dite_eq_left hex]
  have hw : jumpWeight w i ω k =
      L ^ dualLeftCount n Q b ω t * R ^ dualRightCount n Q b ω t := by
    unfold jumpWeight dualLeftCount dualRightCount
    rw [hepoch, ← power_card_filter, ← power_card_filter, ← prod_mul_distrib]
    exact prod_congr rfl fun j _ => marker_weight_on_chain hstep j
  change dualityFun α γ β δ a (dualPath n Q (l, b, r) ω t) =
    (L ^ l * R ^ r) * weightedPath Q w (fun s => bulkWeight a s.1) i ω t
  rw [weightedPath_at w _ hk, hw]
  unfold dualPath
  change dualityFun α γ β δ a
      (l + dualLeftCount n Q b ω t, (ctmcPath Q i ω t).1, r + dualRightCount n Q b ω t) = _
  rw [duality_weight, hp]
  change (L ^ (l + dualLeftCount n Q b ω t) * R ^ (r + dualRightCount n Q b ω t)) *
    bulkWeight a (ctmcJumpChain i ω k).1 = _
  simp only [pow_add]
  ring

private lemma path_integral_sum {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] {Q : Matrix S S ℝ}
    (hQ : IsRateMatrix Q) (i : S) (t : ℝ≥0) (f : S → ℝ) :
    (∫ ω, f (ctmcPath Q i ω t) ∂ctmcInputMeasure hQ) =
      ∑ j, ctmcTransition Q t i j * f j := by
  classical
  let μ := ctmcInputMeasure hQ
  let A (j : S) : Set (Steps S) := {ω | ctmcPath Q i ω t = j}
  let F (j : S) : Steps S → ℝ := (A j).indicator fun _ => f j
  have hA (j : S) : MeasurableSet (A j) :=
    measurable_ctmcPath i t (measurableSet_singleton j)
  have he : (fun ω => f (ctmcPath Q i ω t)) = fun ω => ∑ j, F j ω := by
    funext ω
    rw [sum_eq_single (ctmcPath Q i ω t)]
    · simp [F, A]
    · intro j _ hj
      simp [F, A, Ne.symm hj]
    · simp
  rw [he, integral_finsetSum]
  · exact sum_congr rfl fun j _ => by
      rw [show (∫ ω, F j ω ∂μ) = μ.real (A j) * f j by
        simpa only [F, smul_eq_mul] using integral_indicator_const (f j) (hA j)]
      rw [hQ.ctmcInputMeasure_real_ctmcPath_eq]
  · exact fun j _ => (integrable_const _).indicator (hA j)

private lemma reservoir_ratio {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    v / (u + v) ∈ Set.Icc 0 1 :=
  ⟨div_nonneg hv.le (add_pos hu hv).le, (div_le_one (add_pos hu hv)).mpr (by linarith)⟩

private lemma expectation_duality {lam D α γ β δ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hβ : 0 < β) (hδ : 0 < δ)
    (hQ : IsRateMatrix (dcpRateMatrix n lam D α γ β δ))
    (hQd : IsRateMatrix (dualMarkerRateMatrix n lam D α γ β δ))
    (t : ℝ≥0) (a : Config n) (ξ : DualConfig n) :
    (∫ ω, dualityFun α γ β δ (ctmcPath (dcpRateMatrix n lam D α γ β δ) a ω t) ξ
      ∂ctmcInputMeasure hQ) =
    ∫ ω, dualityFun α γ β δ a (dualPath n (dualMarkerRateMatrix n lam D α γ β δ) ξ ω t)
      ∂ctmcInputMeasure hQd := by
  obtain ⟨l, b, r⟩ := ξ
  let Q := dcpRateMatrix n lam D α γ β δ
  let Qd := dualMarkerRateMatrix n lam D α γ β δ
  let L := γ / (α + γ)
  let R := β / (β + δ)
  let w := markerWeight (n := n) L R
  let f (s : DualMarker n) := bulkWeight a s.1
  let G (t : ℝ) (s : DualMarker n) := ∑ a', ctmcTransition Q t a a' * bulkWeight a' s.1
  have hB (t : ℝ) (ht : 0 ≤ t) (s : DualMarker n) : G t s ∈ Set.Icc 0 1 := by
    refine ⟨sum_nonneg fun a' _ => mul_nonneg (hQ.ctmcTransition_nonneg ht _ _) (bulk_bounds _ _).1,
      ?_⟩
    calc G t s ≤ ∑ a', ctmcTransition Q t a a' * 1 :=
          sum_le_sum fun a' _ => mul_le_mul_of_nonneg_left (bulk_bounds _ _).2
            (hQ.ctmcTransition_nonneg ht _ _)
      _ = 1 := by simp only [mul_one]; exact hQ.sum_ctmcTransition t a
  have hinit (s : DualMarker n) : G 0 s = f s := by
    simp [G, Matrix.one_apply, f]
  have hdiag (s : DualMarker n) : w s s = 1 := by simp [w, markerWeight]
  have hcomm (a' : Config n) (s : DualMarker n) :
      ∑ a'', Q a' a'' * bulkWeight a'' s.1 = ∑ u, Qd s u * w s u * bulkWeight a' u.1 := by
    rw [dcp_row hQ a' (fun a'' => bulkWeight a'' s.1), marker_row hQd a' s]
    simpa [duality_weight] using gen_duality lam D α γ β δ hα hγ hβ hδ a'
      (0, s.1, 0)
  have hd (u : ℝ) (s : DualMarker n) : HasDerivAt (fun t => G t s)
      (∑ j, Qd s j * w s j * G u j) u := by
    have h (j : Config n) : HasDerivAt (fun t => ctmcTransition Q t a j)
        ((ctmcTransition Q u * Q) a j) u := by
      have hh := hasDerivAt_ctmcTransition_forward Q u
      exact hasDerivAt_pi.1 (hasDerivAt_pi.1 hh a) j
    have hG := HasDerivAt.fun_sum (u := univ) fun j _ => (h j).mul_const (bulkWeight j s.1)
    convert hG using 1
    simp only [G, Matrix.mul_apply, mul_sum, sum_mul]
    rw [sum_comm]
    calc ∑ j, ∑ z, Qd s z * w s z * (ctmcTransition Q u a j * bulkWeight j z.1) =
        ∑ j, ctmcTransition Q u a j * ∑ z, Qd s z * w s z * bulkWeight j z.1 := by
          refine sum_congr rfl fun j _ => ?_
          rw [mul_sum]
          exact sum_congr rfl fun _ _ => by ring
      _ = ∑ j, ctmcTransition Q u a j * ∑ z, Q j z * bulkWeight z s.1 := by
        simp only [hcomm]
      _ = ∑ j, ∑ z, ctmcTransition Q u a z * Q z j * bulkWeight j s.1 := by
        rw [sum_comm]
        simp only [mul_sum]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have hR : R ∈ Set.Icc 0 1 := by simpa only [add_comm δ β] using reservoir_ratio hδ hβ
  have hw : ∀ s u, w s u ∈ Set.Icc 0 1 := markerWeight_bounds (reservoir_ratio hα hγ) hR
  have hf (s : DualMarker n) : f s ∈ Set.Icc 0 1 := bulk_bounds _ _
  have hmean := weightedMean_unique hQd w f hw hf (fun u s => G u s)
    (fun u => hB u u.2) (ode_renewal hQd w f hw hf G hB hinit hdiag hd)
  rw [path_integral_sum hQ a t (fun η => dualityFun α γ β δ η (l, b, r)),
    integral_congr_ae (dual_weightedPath hQd a l b r t), integral_const_mul]
  change _ = (L ^ l * R ^ r) * weightedMean hQd w f t (b, 0)
  rw [hmean]
  unfold G
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by rw [duality_weight]; ring

end Helpers

/-- **Duality of the open diffusive contact process** (Theorem 1). Let
`N = n + 1 ≥ 1`, `λ > 0`, `𝒟 > 0` (the source allows `𝒟 ≥ 0`) and
`α, γ, β, δ > 0` as in §2.1. Then: the open-DCP generator applied to `D(·, ξ)`
equals the dual generator applied to `D(η, ·)` (the equation proved in
§2.4.1); the processes are dual, `E_η[D(η_t,ξ)] = E_ξ[D(η,ξ_t)]`; the open DCP
is ergodic (a unique stationary law, attracting from every start) and has no
absorbing state; every dual configuration with empty bulk is absorbing while
the dual has no unique stationary law; the dual bulk empties almost surely from
every start; and the stationary probability that all sites of `A` are healthy
is the expected limiting sink weight for the dual started from one particle on
each site of `A` and empty sinks.

Source: Franceschini, Saada, Schütz and Velasco (2026), Theorem 1 and §2.3,
doi:10.1016/j.spa.2025.104773. -/
public theorem dcp_duality (n : ℕ) (lam D α γ β δ : ℝ)
    (hlam : 0 < lam) (hD : 0 < D)
    (hα : 0 < α) (hγ : 0 < γ) (hβ : 0 < β) (hδ : 0 < δ)
    (hQ : IsRateMatrix (dcpRateMatrix n lam D α γ β δ))
    (hQd : IsRateMatrix (dualMarkerRateMatrix n lam D α γ β δ)) :
    (∀ (η : Config n) (ξ : DualConfig n),
      dcpGen lam D α γ β δ (fun η' => dualityFun α γ β δ η' ξ) η =
      dualGen lam D α γ β δ (fun ξ' => dualityFun α γ β δ η ξ') ξ)
    ∧ (∀ (t : ℝ≥0) (η : Config n) (ξ : DualConfig n),
      (∫ ω, dualityFun α γ β δ
          (ctmcPath (dcpRateMatrix n lam D α γ β δ) η ω t) ξ
        ∂(ctmcInputMeasure hQ))
      = ∫ ω, dualityFun α γ β δ η
          (dualPath n (dualMarkerRateMatrix n lam D α γ β δ) ξ ω t)
        ∂(ctmcInputMeasure hQd))
    ∧ (∃! π : Config n → ℝ,
      IsDcpStationaryLaw n (dcpRateMatrix n lam D α γ β δ) π
      ∧ ∀ (η j : Config n), Tendsto
        (fun t : ℝ≥0 => ctmcTransition (dcpRateMatrix n lam D α γ β δ) (t : ℝ) η j)
        atTop (𝓝 (π j)))
    ∧ (∀ η : Config n, ∃ η' : Config n,
      η' ≠ η ∧ 0 < dcpRateMatrix n lam D α γ β δ η η')
    ∧ (∀ ξ : DualConfig n, (∀ x, ξ.2.1 x = 0) →
        ∀ ξ' : DualConfig n, ξ' ≠ ξ → dualRateMatrix n lam D α γ β δ ξ ξ' = 0)
    ∧ ¬∃! π : DualConfig n → ℝ,
        IsDualStationaryLaw n (dualRateMatrix n lam D α γ β δ) π
    ∧ (∀ ξ : DualConfig n, ∀ᵐ ω ∂(ctmcInputMeasure hQd),
        ∀ᶠ t : ℝ≥0 in atTop, ∀ x,
          (dualPath n (dualMarkerRateMatrix n lam D α γ β δ) ξ ω t).2.1 x = 0)
    ∧ (∀ π : Config n → ℝ,
      IsDcpStationaryLaw n (dcpRateMatrix n lam D α γ β δ) π →
        ∀ A : Finset (Fin (n + 1)),
          ENNReal.ofReal
            (∑ η ∈ Finset.univ.filter (fun η => ∀ x ∈ A, η x = 0), π η)
          = ∫⁻ ω, (ENNReal.ofReal (γ / (α + γ))
              ^ ENNReal.toReal (dualLeftLimit n
                (dualMarkerRateMatrix n lam D α γ β δ) (dualStartConfig n A) ω)
            * ENNReal.ofReal (β / (β + δ))
              ^ ENNReal.toReal (dualRightLimit n
                (dualMarkerRateMatrix n lam D α γ β δ) (dualStartConfig n A) ω))
            ∂(ctmcInputMeasure hQd))
    := by
  obtain ⟨π, hπ, hlim, huniq⟩ :=
    stationary_limit hQ (open_reaches hlam hD.le hα hγ hβ.le hδ.le hQ)
  refine ⟨gen_duality lam D α γ β δ hα hγ hβ hδ,
    expectation_duality hα hγ hβ hδ hQ hQd, ⟨π, ⟨hπ, hlim⟩, ?_⟩,
    open_no_absorbing lam D α γ β δ hlam.le hD.le hα hγ hβ.le hδ.le, ?_, ?_⟩
  · intro ρ hρ
    exact huniq ρ hρ.1.2.1 hρ.1.2.2
  · intro ξ h ξ' _
    exact empty_row lam D α γ β δ ξ ξ' h
  · -- The last two propositions lie inside the frozen uniqueness predicate and are independent
    -- of the stationary law of the dual.
    rintro ⟨ρ, hρ, hUnique⟩
    apply dual_many_stationary (n := n) lam D α γ β δ
    exact ⟨ρ, hρ.1, fun σ hσ => hUnique σ ⟨hσ, hρ.2⟩⟩

end WantedExt.Biology.Epidemiology.DiffusiveContactProcessDualityWanted

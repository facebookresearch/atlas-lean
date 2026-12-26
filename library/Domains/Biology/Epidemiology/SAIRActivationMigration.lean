/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.PerformanceDifference
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Geometry.Convex.ConvexSpace.Topology
import MathlibExt.Analysis.Convex.KakutaniFixedPoint
import MathlibExt.Analysis.Convex.StdSimplexWeights
import MathlibExt.GameTheory.MeanFieldEquilibrium

/-!
# Stationary equilibria of the SAIR activation–migration game

A large population of agents lives in finitely many zones `Z`. An agent's state is an infection
state `s ∈ {S, A, I, R, U}` (`Infection`) and a zone `z`; every day it chooses an activation
degree `a ∈ {0, …, aMax}`, the number of agents it meets, and a destination zone `z̃`. A policy
`π` gives a probability vector over the actions `(a, z̃)` in each agent state, and with the
distribution `d` of the agents over the agent states it forms the social state `(π, d)`.

At a social state, susceptible agents are infected through their contacts with asymptomatic and
symptomatic agents in their zone (`infectionProb`), and every agent earns an activation reward,
pays the migration cost when it moves and the cost of illness in `I`. This gives one agent's
Markov decision process `mdp θ π d`, built on CSLibExt's finite MDPs
(`Cslib.Algorithms.Lean.MarkovDecision.MDP`). The value `V(π, d)` of the policy (`value`) is
CSLibExt's `stochValue`, which is `(I - α P(π, d))⁻¹ R(π)` (`value_eq_inv_mulVec`); the
single-stage deviation reward `Q` (`deviationReward`) is CSLibExt's `stochQValue`. Best
responses (`bestResponse`) maximize `Q` over the probability vectors on the actions, and a
stationary equilibrium (`IsStationaryEquilibrium`) is a social state in which every agent state
plays a best response and `d` is stationary.

## Main results

* `stationary_equilibria`: with at least one zone, a stationary equilibrium exists; and, for
  `α > 0` and `c_mig > 0`, at a distribution with no mass on `A`, `I`, `U`, nor on `(s, z)` with
  `z ∈ Z⁰_s`, a policy that follows the rule of the source's Proposition 1 in `S` and `R`
  (`FollowsRule`) keeps the distribution stationary and is a best response in `S` and `R`, every
  best response at that distribution uses only the activation degrees `A*_{s,z}`, and the policy
  in `A`, `I` and `U` can be chosen so that the social state is a stationary equilibrium.

Existence is Kakutani's theorem (`MathlibExt.Analysis.Convex.KakutaniFixedPoint.exists_mem_self`)
for the correspondence `(π, d) ↦ (∏ B(π, d), {d P(π, d)})` on the product of simplices; the closed
graph comes from the continuity of `Q` and `P` in the social state, through CSLibExt's
`tendsto_mrpValue_of_tendsto`. Best responses are characterized by their supports through
`MathlibExt.GameTheory.MeanFieldEquilibrium.isMeanFieldEquilibrium_iff`. At a distribution with
no mass on `A` and `I`, the infection states `S` and `R` never change. For `α > 0` and
`c_mig > 0`, the values there of the `S` and `R` agents that follow the rule are `ruleValue`:
staying forever in `z` is worth `r*_act[s, z] / (1 - α)`, and leaving `z` for a best zone
`r*_act[s, z] - c_mig + α r̄_act[s] / (1 - α)`, which is better exactly on `Z⁰_s`.

## Relation to the source

* The source's policies satisfy `π[· | S, z] = π[· | A, z] = π[· | U, z]` (`SharesUnawarePolicy`).
  `IsStationaryEquilibrium` does not require it, and the existence of item 1 is over all
  policies; with the requirement, some parameters admit no stationary equilibrium (see the test
  file).
* Proposition 1 of the source lists five conditions on a social state: no mass on `A`, `I`, `U`;
  no mass on `(s, z)` with `z ∈ Z⁰_s`; activation degrees in `A*_{s,z}`; departure from the zones
  of `Z⁰_s` to zones of `Z̄_s`; and no migration from the other zones. It states that every social
  state that meets them in all five infection states is a stationary equilibrium, and its proof
  (Appendix) argues for the agents in `S` and `R`. The rule need not be a best response in
  infection states that change, such as `I`, `A` and `U` (see the test file), so
  `stationary_equilibria` states the parts that hold.
* `δ^R_U > 0` is not used.

## References

* E. Elokda, S. Bolognani, A. R. Hota, "A Dynamic Population Model of Strategic Interaction and
  Migration under Epidemic Risk", arXiv:2109.03182 (2021); published in the 2021 60th IEEE
  Conference on Decision and Control (CDC), 2085–2091.
* E. Elokda, A. Censi, S. Bolognani, "Dynamic population games", arXiv:2104.14662 (2021),
  Theorem 1.
-/

@[expose] public section

namespace Domains.Biology.Epidemiology.SAIRActivationMigration

open Finset Filter Topology Convexity Matrix
open Cslib.Algorithms.Lean.MarkovDecision.Simplex MathlibExt.GameTheory.MeanFieldEquilibrium

/-- **Infection states of the SAIR activation–migration game.** An agent is susceptible (`S`),
infected and asymptomatic (`A`), infected and symptomatic (`I`), recovered and aware of it (`R`),
or recovered without having shown symptoms and unaware of it (`U`).

Source: E. Elokda, S. Bolognani, A. R. Hota, "A Dynamic Population Model of Strategic Interaction
and Migration under Epidemic Risk", arXiv:2109.03182 (2021), Section II.A. -/
inductive Infection where
  /-- Susceptible. -/
  | S
  /-- Infected and asymptomatic. -/
  | A
  /-- Infected and symptomatic. -/
  | I
  /-- Recovered, and aware of it. -/
  | R
  /-- Recovered without having shown symptoms, and unaware of it. -/
  | U
  deriving DecidableEq

-- `S` is the default infection state.
instance : Inhabited Infection := ⟨.S⟩

/-- The enumeration of `Infection` is `{S, A, I, R, U}`. -/
instance : Fintype Infection where
  elems := {.S, .A, .I, .R, .U}
  complete x := by cases x <;> simp

-- A sum over the five infection states.
theorem sum_infection {M : Type*} [AddCommMonoid M] (f : Infection → M) :
    ∑ s, f s = f .S + f .A + f .I + f .R + f .U := by
  rw [show (univ : Finset Infection) = {.S, .A, .I, .R, .U} from rfl]
  simp [add_assoc]

/-- **Parameters of the SAIR activation–migration game.** For a type `Z` of zones and a largest
activation degree `aMax` (activation degrees `a ∈ {0, …, aMax}`, as `Fin (aMax + 1)`):
* the per-contact infection probabilities `β_A, β_I ∈ [0, 1]` from asymptomatic and symptomatic
  contacts;
* the numbers `δ^I_A, δ^U_A ≥ 0` with `δ^I_A + δ^U_A ≤ 1`, for an asymptomatic agent showing
  symptoms and recovering unknowingly, and `δ^R_I, δ^R_U ∈ [0, 1]`, for a symptomatic agent
  recovering and an unknowingly recovered agent learning of its recovery;
* the fictitious activity `ε > 0`;
* the social benefit `o[a]`, the lockdown cost `c[s, z, a]`, the migration cost `c_mig` and the
  cost `c_dis` of illness, any real numbers;
* the discount factor `α ∈ [0, 1)`.

The source also takes `δ^I_A > 0`, `δ^R_I > 0`, `o ≥ 0` non-decreasing with `o[0] = 0`,
`c ≥ 0` non-decreasing in `a` with `c[I, z, a] ≥ c[S, z, a] = c[A, z, a] = c[U, z, a] ≥
c[R, z, a]`, and `c_mig ≥ 0`; these are not fields of the structure.

Source: E. Elokda, S. Bolognani, A. R. Hota, "A Dynamic Population Model of Strategic Interaction
and Migration under Epidemic Risk", arXiv:2109.03182 (2021), Section II.C (`β_A`, `β_I`, the `δ`s
and `ε`), Section II.D (`o`, `c`, `c_mig`, `c_dis`) and Section II.E (`α ∈ [0, 1)`). -/
structure Parameters (Z : Type*) (aMax : ℕ) where
  /-- The per-contact infection probability `β_A` from an asymptomatic contact. -/
  βA : ℝ
  /-- The per-contact infection probability `β_I` from a symptomatic contact. -/
  βI : ℝ
  /-- The probability `δ^I_A` that an asymptomatic agent shows symptoms. -/
  δIA : ℝ
  /-- The probability `δ^U_A` that an asymptomatic agent recovers unknowingly. -/
  δUA : ℝ
  /-- The probability `δ^R_I` that a symptomatic agent recovers. -/
  δRI : ℝ
  /-- The probability `δ^R_U` that an unknowingly recovered agent learns of its recovery. -/
  δRU : ℝ
  /-- The fictitious activity `ε`. -/
  ε : ℝ
  /-- The social benefit `o[a]` of activation degree `a`. -/
  o : Fin (aMax + 1) → ℝ
  /-- The lockdown cost `c[s, z, a]`. -/
  c : Infection → Z → Fin (aMax + 1) → ℝ
  /-- The migration cost `c_mig`. -/
  cMig : ℝ
  /-- The cost `c_dis` of being ill. -/
  cDis : ℝ
  /-- The discount factor `α`. -/
  α : ℝ
  βA_nonneg : 0 ≤ βA
  βA_le_one : βA ≤ 1
  βI_nonneg : 0 ≤ βI
  βI_le_one : βI ≤ 1
  δIA_nonneg : 0 ≤ δIA
  δUA_nonneg : 0 ≤ δUA
  δIA_add_δUA_le_one : δIA + δUA ≤ 1
  δRI_nonneg : 0 ≤ δRI
  δRI_le_one : δRI ≤ 1
  δRU_nonneg : 0 ≤ δRU
  δRU_le_one : δRU ≤ 1
  ε_pos : 0 < ε
  α_nonneg : 0 ≤ α
  α_lt_one : α < 1

-- Agent states `(s, z)`.
abbrev State (Z : Type*) := Infection × Z

-- Actions `(a, z̃)`: an activation degree `a ∈ {0, …, aMax}` and a destination zone `z̃`.
abbrev Action (Z : Type*) (aMax : ℕ) := Fin (aMax + 1) × Z

-- Policies `π[a, z̃ | s, z]`: a probability vector over the actions in each agent state.
abbrev Policy (Z : Type*) (aMax : ℕ) := StochasticPolicy (State Z) (Action Z aMax)

variable {Z : Type*} [Fintype Z] {aMax : ℕ}

-- The mass of activity of the agents in infection state `s` and zone `z`,
-- `d[s, z] ∑_{a, z̃} a π[a, z̃ | s, z]`.
def stateActivity (π : Policy Z aMax) (d : StdSimplex ℝ (State Z)) (s : Infection) (z : Z) :
    ℝ :=
  d.weights (s, z) * ∑ y : Action Z aMax, ((y.1 : ℕ) : ℝ) * π.prob (s, z) y

-- The mass of activity `e_z(π, d)` in zone `z`.
def activity (π : Policy Z aMax) (d : StdSimplex ℝ (State Z)) (z : Z) : ℝ :=
  ∑ s, stateActivity π d s z

-- The share `γ^s_z = e^s_z / (e_z + ε)` of infection state `s` in the activity of zone `z`.
noncomputable def encounterProb (θ : Parameters Z aMax) (π : Policy Z aMax)
    (d : StdSimplex ℝ (State Z)) (s : Infection) (z : Z) : ℝ :=
  stateActivity π d s z / (activity π d z + θ.ε)

-- `q_z = 1 - β_A γ^A_z - β_I γ^I_z`, for one contact in zone `z` that does not infect.
noncomputable def escapeProb (θ : Parameters Z aMax) (π : Policy Z aMax)
    (d : StdSimplex ℝ (State Z)) (z : Z) : ℝ :=
  1 - θ.βA * encounterProb θ π d .A z - θ.βI * encounterProb θ π d .I z

/-- **Infection-state transitions of the SAIR activation–migration game.** At the social state
`(π, d)`, a policy `π` and a distribution `d` over the agent states `(s, z)`, the number
`infectionProb θ π d s z a s'` is the entry `P[s' | s, z, a](π, d)` of the infection-state
transition law of an agent in state `s` and zone `z` with activation degree `a`:
* from `S`, to `S` it is `q_z ^ a` and to `A` it is `1 - q_z ^ a`, where
  `q_z = 1 - β_A γ^A_z - β_I γ^I_z`, `γ^s_z = e^s_z / (e_z + ε)`,
  `e^s_z = d[s, z] ∑_{a', z̃} a' π[a', z̃ | s, z]` is the mass of activity of state `s` in zone
  `z` and `e_z = ∑_s e^s_z` that of zone `z` (with `q_z ^ 0 = 1`);
* from `A`, to `I` it is `δ^I_A`, to `U` it is `δ^U_A` and to `A` it is `1 - δ^I_A - δ^U_A`;
* from `I`, to `R` it is `δ^R_I` and to `I` it is `1 - δ^R_I`;
* from `U`, to `R` it is `δ^R_U` and to `U` it is `1 - δ^R_U`;
* from `R`, to `R` it is `1`;
and it is `0` for every other pair `(s, s')`.

Source: E. Elokda, S. Bolognani, A. R. Hota, "A Dynamic Population Model of Strategic Interaction
and Migration under Epidemic Risk", arXiv:2109.03182 (2021), Section II.C, the masses of activity,
equations (3) and (4), and the transitions after them. -/
noncomputable def infectionProb (θ : Parameters Z aMax) (π : Policy Z aMax)
    (d : StdSimplex ℝ (State Z)) : Infection → Z → Fin (aMax + 1) → Infection → ℝ
  | .S, z, a, .S => escapeProb θ π d z ^ (a : ℕ)
  | .S, z, a, .A => 1 - escapeProb θ π d z ^ (a : ℕ)
  | .A, _, _, .A => 1 - θ.δIA - θ.δUA
  | .A, _, _, .I => θ.δIA
  | .A, _, _, .U => θ.δUA
  | .I, _, _, .I => 1 - θ.δRI
  | .I, _, _, .R => θ.δRI
  | .U, _, _, .U => 1 - θ.δRU
  | .U, _, _, .R => θ.δRU
  | .R, _, _, .R => 1
  | _, _, _, _ => 0

section Basic

variable (θ : Parameters Z aMax) (π : Policy Z aMax) (d : StdSimplex ℝ (State Z))

-- Masses of activity are nonnegative.
theorem stateActivity_nonneg (s : Infection) (z : Z) : 0 ≤ stateActivity π d s z :=
  mul_nonneg (d.weights_nonneg _) (sum_nonneg fun _ _ =>
    mul_nonneg (Nat.cast_nonneg _) (π.prob_nonneg _ _))

-- The mass of activity of a zone is nonnegative.
theorem activity_nonneg (z : Z) : 0 ≤ activity π d z :=
  sum_nonneg fun s _ => stateActivity_nonneg π d s z

-- `γ^s_z ≥ 0`.
theorem encounterProb_nonneg (s : Infection) (z : Z) : 0 ≤ encounterProb θ π d s z :=
  div_nonneg (stateActivity_nonneg π d s z)
    (add_nonneg (activity_nonneg π d z) θ.ε_pos.le)

-- `γ^A_z + γ^I_z ≤ 1`, as `ε > 0`.
theorem encounterProb_add_le_one (z : Z) :
    encounterProb θ π d .A z + encounterProb θ π d .I z ≤ 1 := by
  have hpos : 0 < activity π d z + θ.ε := add_pos_of_nonneg_of_pos (activity_nonneg π d z) θ.ε_pos
  rw [encounterProb, encounterProb, ← add_div, div_le_one hpos]
  have h : stateActivity π d .A z + stateActivity π d .I z ≤ activity π d z := by
    rw [activity, sum_infection]
    linarith [stateActivity_nonneg π d .S z, stateActivity_nonneg π d .R z,
      stateActivity_nonneg π d .U z]
  linarith [θ.ε_pos]

-- `q_z ≥ 0`, as `β_A, β_I ≤ 1` and `γ^A_z + γ^I_z ≤ 1`.
theorem escapeProb_nonneg (z : Z) : 0 ≤ escapeProb θ π d z := by
  have h1 := encounterProb_add_le_one θ π d z
  have hA := encounterProb_nonneg θ π d .A z
  have hI := encounterProb_nonneg θ π d .I z
  rw [escapeProb]
  nlinarith [θ.βA_le_one, θ.βI_le_one, θ.βA_nonneg, θ.βI_nonneg]

-- `q_z ≤ 1`, as `β_A, β_I ≥ 0`.
theorem escapeProb_le_one (z : Z) : escapeProb θ π d z ≤ 1 := by
  have hA := encounterProb_nonneg θ π d .A z
  have hI := encounterProb_nonneg θ π d .I z
  rw [escapeProb]
  nlinarith [θ.βA_nonneg, θ.βI_nonneg]

-- The infection-state transition weights are nonnegative.
theorem infectionProb_nonneg (s : Infection) (z : Z) (a : Fin (aMax + 1)) (s' : Infection) :
    0 ≤ infectionProb θ π d s z a s' := by
  have h0 := escapeProb_nonneg θ π d z
  have h1 := escapeProb_le_one θ π d z
  have hp0 : 0 ≤ escapeProb θ π d z ^ (a : ℕ) := pow_nonneg h0 _
  have hp1 : escapeProb θ π d z ^ (a : ℕ) ≤ 1 := pow_le_one₀ h0 h1
  cases s <;> cases s' <;> simp only [infectionProb, le_refl, zero_le_one] <;>
    linarith [θ.δIA_nonneg, θ.δUA_nonneg, θ.δIA_add_δUA_le_one, θ.δRI_nonneg, θ.δRI_le_one,
      θ.δRU_nonneg, θ.δRU_le_one]

-- The infection-state transition weights out of each `(s, z, a)` sum to `1`.
theorem sum_infectionProb (s : Infection) (z : Z) (a : Fin (aMax + 1)) :
    ∑ s', infectionProb θ π d s z a s' = 1 := by
  rw [sum_infection]
  cases s <;> simp only [infectionProb] <;> ring

end Basic

/-! ### A fixed point of best responses (Kakutani) -/

section Kakutani

variable {X Y : Type*} [Fintype X] [Fintype Y]

-- The weights of the policies and of the state distributions, a compact convex subset of a
-- finite-dimensional real normed space.
private def socialSet (X Y : Type*) [Fintype X] [Fintype Y] : Set ((X → Y → ℝ) × (X → ℝ)) :=
  {e | (∀ x y, 0 ≤ e.1 x y) ∧ (∀ x, ∑ y, e.1 x y = 1) ∧ (∀ x, 0 ≤ e.2 x) ∧ ∑ x, e.2 x = 1}

-- `socialSet` is the set of the weights of the pairs of a policy and a distribution.
private theorem socialSet_eq_range : socialSet X Y = Set.range
    (fun p : (X → StdSimplex ℝ Y) × StdSimplex ℝ X =>
      ((fun x y => (p.1 x).weights y), fun x => p.2.weights x)) := by
  ext ⟨f, g⟩
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨(fun x => StdSimplex.ofWeights (f x) (h1 x) (h2 x), StdSimplex.ofWeights g h3 h4),
      by simp only [StdSimplex.ofWeights_weights]⟩
  · rintro ⟨⟨π, d⟩, h⟩
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨fun x y => (π x).weights_nonneg y, fun x => (π x).total_of_fintype,
      fun x => d.weights_nonneg x, d.total_of_fintype⟩

-- `socialSet` is compact, as the image of a product of simplices
-- (`Convexity.StdSimplex.compactSpace`), and so closed.
private theorem isCompact_socialSet : IsCompact (socialSet X Y) := by
  rw [socialSet_eq_range]
  exact isCompact_range (by fun_prop)

-- `socialSet` is convex.
private theorem convex_socialSet : Convex ℝ (socialSet X Y) := by
  intro e he e' he' a b ha hb hab
  refine ⟨fun x y => ?_, fun x => ?_, fun x => ?_, ?_⟩
  · simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (he.1 x y)) (mul_nonneg hb (he'.1 x y))
  · simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, he.2.1 x, he'.2.1 x, mul_one, mul_one, hab]
  · simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (he.2.2.1 x)) (mul_nonneg hb (he'.2.2.1 x))
  · simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, he.2.2.2, he'.2.2.2, mul_one, mul_one, hab]

-- The policy that a point of `socialSet` encodes, row by row.
private noncomputable def decodePolicy [Nonempty Y] (e : (X → Y → ℝ) × (X → ℝ)) (x : X) :
    StdSimplex ℝ Y :=
  open scoped Classical in
  if h : (∀ y, 0 ≤ e.1 x y) ∧ ∑ y, e.1 x y = 1 then StdSimplex.ofWeights (e.1 x) h.1 h.2
  else StdSimplex.single (Classical.arbitrary Y)

-- The state distribution that a point of `socialSet` encodes.
private noncomputable def decodeDist [Nonempty X] (e : (X → Y → ℝ) × (X → ℝ)) :
    StdSimplex ℝ X :=
  open scoped Classical in
  if h : (∀ x, 0 ≤ e.2 x) ∧ ∑ x, e.2 x = 1 then StdSimplex.ofWeights e.2 h.1 h.2
  else StdSimplex.single (Classical.arbitrary X)

private theorem decodePolicy_weights [Nonempty Y] {e : (X → Y → ℝ) × (X → ℝ)}
    (he : e ∈ socialSet X Y) (x : X) (y : Y) : (decodePolicy e x).weights y = e.1 x y := by
  rw [decodePolicy, dite_eq_left ⟨fun y => he.1 x y, he.2.1 x⟩, StdSimplex.ofWeights_weights]

private theorem decodeDist_weights [Nonempty X] {e : (X → Y → ℝ) × (X → ℝ)}
    (he : e ∈ socialSet X Y) (x : X) : (decodeDist e).weights x = e.2 x := by
  rw [decodeDist, dite_eq_left ⟨he.2.2.1, he.2.2.2⟩, StdSimplex.ofWeights_weights]

-- Kakutani's theorem for best responses. Let `X` and `Y` be finite and nonempty, `T ⊆ X`, `π₀`
-- a policy, `Q π d x y` a real number and `F π d` a probability vector over `X`, both
-- sequentially continuous in the weights of the policy `π` and of the distribution `d`. Then
-- some `π` and `d` have `π x = π₀ x` for `x ∈ T`, `Q π d x y' ≤ ∑_y π[y | x] Q π d x y` for
-- every `x ∉ T` and every `y'`, and `d = F π d`.
private theorem exists_fixedPoint [Nonempty X] [Nonempty Y] (T : Set X)
    (π₀ : X → StdSimplex ℝ Y) (Q : (X → StdSimplex ℝ Y) → StdSimplex ℝ X → X → Y → ℝ)
    (F : (X → StdSimplex ℝ Y) → StdSimplex ℝ X → X → ℝ)
    (hF0 : ∀ π d x, 0 ≤ F π d x) (hF1 : ∀ π d, ∑ x, F π d x = 1)
    (hQ : ∀ (π : ℕ → X → StdSimplex ℝ Y) (d : ℕ → StdSimplex ℝ X) (π' : X → StdSimplex ℝ Y)
      (d' : StdSimplex ℝ X),
      (∀ x y, Tendsto (fun n => (π n x).weights y) atTop (𝓝 ((π' x).weights y))) →
      (∀ x, Tendsto (fun n => (d n).weights x) atTop (𝓝 (d'.weights x))) →
      ∀ x y, Tendsto (fun n => Q (π n) (d n) x y) atTop (𝓝 (Q π' d' x y)))
    (hF : ∀ (π : ℕ → X → StdSimplex ℝ Y) (d : ℕ → StdSimplex ℝ X) (π' : X → StdSimplex ℝ Y)
      (d' : StdSimplex ℝ X),
      (∀ x y, Tendsto (fun n => (π n x).weights y) atTop (𝓝 ((π' x).weights y))) →
      (∀ x, Tendsto (fun n => (d n).weights x) atTop (𝓝 (d'.weights x))) →
      ∀ x, Tendsto (fun n => F (π n) (d n) x) atTop (𝓝 (F π' d' x))) :
    ∃ (π : X → StdSimplex ℝ Y) (d : StdSimplex ℝ X), (∀ x ∈ T, π x = π₀ x) ∧
      (∀ x ∉ T, ∀ y', Q π d x y' ≤ ∑ y, (π x).weights y * Q π d x y) ∧
      ∀ x, d.weights x = F π d x := by
  classical
  let Qe : (X → Y → ℝ) × (X → ℝ) → X → Y → ℝ := fun e => Q (decodePolicy e) (decodeDist e)
  let Fe : (X → Y → ℝ) × (X → ℝ) → X → ℝ := fun e => F (decodePolicy e) (decodeDist e)
  let Φ : (X → Y → ℝ) × (X → ℝ) → Set ((X → Y → ℝ) × (X → ℝ)) := fun e =>
    {e' | e' ∈ socialSet X Y ∧ (∀ x ∈ T, ∀ y, e'.1 x y = (π₀ x).weights y) ∧
      (∀ x ∉ T, ∀ y', Qe e x y' ≤ ∑ y, e'.1 x y * Qe e x y) ∧ ∀ x, e'.2 x = Fe e x}
  -- the coordinates of a convergent sequence converge
  have hc1 : ∀ {u : ℕ → (X → Y → ℝ) × (X → ℝ)} {p}, Tendsto u atTop (𝓝 p) →
      ∀ x y, Tendsto (fun n => (u n).1 x y) atTop (𝓝 (p.1 x y)) := fun hu x y =>
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 ((continuous_fst.tendsto _).comp hu) x) y
  have hc2 : ∀ {u : ℕ → (X → Y → ℝ) × (X → ℝ)} {p}, Tendsto u atTop (𝓝 p) →
      ∀ x, Tendsto (fun n => (u n).2 x) atTop (𝓝 (p.2 x)) := fun hu x =>
    tendsto_pi_nhds.1 ((continuous_snd.tendsto _).comp hu) x
  -- decoding is sequentially continuous on `socialSet`
  have hdec : ∀ {u : ℕ → (X → Y → ℝ) × (X → ℝ)} {p}, (∀ n, u n ∈ socialSet X Y) →
      p ∈ socialSet X Y → Tendsto u atTop (𝓝 p) →
      (∀ x y, Tendsto (fun n => (decodePolicy (u n) x).weights y) atTop
        (𝓝 ((decodePolicy p x).weights y))) ∧
      ∀ x, Tendsto (fun n => (decodeDist (u n)).weights x) atTop (𝓝 ((decodeDist p).weights x)) :=
    fun hu hp hlim => ⟨fun x y => by
      simpa only [decodePolicy_weights (hu _), decodePolicy_weights hp] using hc1 hlim x y,
      fun x => by simpa only [decodeDist_weights (hu _), decodeDist_weights hp] using hc2 hlim x⟩
  have hKne : (socialSet X Y).Nonempty := by
    obtain ⟨y₀⟩ := (inferInstance : Nonempty Y)
    obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
    exact ⟨(fun _ y => if y = y₀ then 1 else 0, fun x => if x = x₀ then 1 else 0),
      fun x y => by positivity, fun x => by simp, fun x => by positivity, by simp⟩
  have hΦne : ∀ e ∈ socialSet X Y, (Φ e).Nonempty := by
    intro e _
    choose ym _ hym using fun x => exists_max_image univ (Qe e x) univ_nonempty
    refine ⟨(fun x y => if x ∈ T then (π₀ x).weights y else if y = ym x then 1 else 0,
      Fe e), ⟨fun x y => ?_, fun x => ?_, hF0 _ _, hF1 _ _⟩, fun x hx y => by simp [hx],
      fun x hx y' => ?_, fun x => rfl⟩
    · dsimp only
      split_ifs <;> simp
    · dsimp only
      by_cases hx : x ∈ T <;> simp [hx]
    · simp only [hx, ite_false, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
      exact hym x y' (mem_univ _)
  have hΦcv : ∀ e ∈ socialSet X Y, Convex ℝ (Φ e) := by
    intro e _ e₁ he₁ e₂ he₂ a b ha hb hab
    refine ⟨convex_socialSet he₁.1 he₂.1 ha hb hab, fun x hx y => ?_, fun x hx y' => ?_,
      fun x => ?_⟩
    · simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        he₁.2.1 x hx y, he₂.2.1 x hx y]
      rw [← add_mul, hab, one_mul]
    · simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
        sum_add_distrib, mul_assoc, ← mul_sum]
      have h₁ := mul_le_mul_of_nonneg_left (he₁.2.2.1 x hx y') ha
      have h₂ := mul_le_mul_of_nonneg_left (he₂.2.2.1 x hx y') hb
      have h₃ : a * Qe e x y' + b * Qe e x y' = Qe e x y' := by rw [← add_mul, hab, one_mul]
      linarith
    · simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        he₁.2.2.2 x, he₂.2.2.2 x]
      rw [← add_mul, hab, one_mul]
  have hΦK : ∀ e ∈ socialSet X Y, Φ e ⊆ socialSet X Y := fun e _ e' he' => he'.1
  have hgraph : IsClosed {q : ((X → Y → ℝ) × (X → ℝ)) × ((X → Y → ℝ) × (X → ℝ)) |
      q.1 ∈ socialSet X Y ∧ q.2 ∈ Φ q.1} := by
    refine IsSeqClosed.isClosed fun {u} {p} hu hlim => ?_
    have hlim1 : Tendsto (fun n => (u n).1) atTop (𝓝 p.1) := (continuous_fst.tendsto _).comp hlim
    have hlim2 : Tendsto (fun n => (u n).2) atTop (𝓝 p.2) := (continuous_snd.tendsto _).comp hlim
    have hp1 : p.1 ∈ socialSet X Y :=
      isCompact_socialSet.isClosed.mem_of_tendsto hlim1 (Eventually.of_forall fun n => (hu n).1)
    have hp2 : p.2 ∈ socialSet X Y :=
      isCompact_socialSet.isClosed.mem_of_tendsto hlim2
        (Eventually.of_forall fun n => (hu n).2.1)
    obtain ⟨hπ, hd⟩ := hdec (fun n => (hu n).1) hp1 hlim1
    have hQe := hQ _ _ _ _ hπ hd
    have hFe := hF _ _ _ _ hπ hd
    refine ⟨hp1, hp2, fun x hx y => ?_, fun x hx y' => ?_, fun x => ?_⟩
    · exact tendsto_nhds_unique (hc1 hlim2 x y)
        (by simp only [(hu _).2.2.1 x hx y]; exact tendsto_const_nhds)
    · exact le_of_tendsto_of_tendsto' (hQe x y')
        (tendsto_finsetSum _ fun y _ => (hc1 hlim2 x y).mul (hQe x y))
        fun n => (hu n).2.2.2.1 x hx y'
    · exact tendsto_nhds_unique (hc2 hlim2 x)
        (by simp only [(hu _).2.2.2.2 x]; exact hFe x)
  obtain ⟨e, -, heΦ⟩ := MathlibExt.Analysis.Convex.KakutaniFixedPoint.exists_mem_self
    isCompact_socialSet convex_socialSet hKne hΦne hΦcv hΦK hgraph
  obtain ⟨heK, hT, hBR, hFix⟩ := heΦ
  refine ⟨decodePolicy e, decodeDist e, fun x hx => ?_, fun x hx y' => ?_, fun x => ?_⟩
  · ext y
    rw [decodePolicy_weights heK, hT x hx y]
  · simpa only [decodePolicy_weights heK] using hBR x hx y'
  · rw [decodeDist_weights heK]
    exact hFix x

end Kakutani

/-! ### Continuity in the social state -/

-- For `0 ≤ γ < 1`, row-stochastic matrices `P n` converging entrywise to a row-stochastic `P₀`,
-- and rewards `c n` converging to `c₀`, the values converge: CSLibExt's
-- `tendsto_mrpValue_of_tendsto` for the matrices, and the bound `abs_mrpValue_le` for the
-- rewards.
private theorem tendsto_mrpValue_matrix_reward {S : Type*} [Fintype S] [DecidableEq S]
    {P : ℕ → Matrix S S ℝ} (hP : ∀ n, P n ∈ rowStochastic ℝ S) {P₀ : Matrix S S ℝ}
    (hP₀ : P₀ ∈ rowStochastic ℝ S) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {c : ℕ → S → ℝ}
    {c₀ : S → ℝ} (hPt : ∀ s s', Tendsto (fun n => P n s s') atTop (𝓝 (P₀ s s')))
    (hct : ∀ s, Tendsto (fun n => c n s) atTop (𝓝 (c₀ s))) (s₀ : S) :
    Tendsto (fun n => mrpValue (P n) (hP n) hγ0 hγ1 (c n) s₀) atTop
      (𝓝 (mrpValue P₀ hP₀ hγ0 hγ1 c₀ s₀)) := by
  have hsplit : ∀ n, mrpValue (P n) (hP n) hγ0 hγ1 (c n) s₀ =
      mrpValue (P n) (hP n) hγ0 hγ1 (c n - c₀) s₀ + mrpValue (P n) (hP n) hγ0 hγ1 c₀ s₀ := by
    intro n
    rw [mrpValue_sub, Pi.sub_apply, sub_add_cancel]
  simp only [hsplit]
  rw [← zero_add (mrpValue P₀ hP₀ hγ0 hγ1 c₀ s₀)]
  refine Tendsto.add ?_ (tendsto_mrpValue_of_tendsto hP hP₀ hγ0 hγ1 hPt c₀ s₀)
  have hE : Tendsto (fun n => ∑ s, |c n s - c₀ s|) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (univ : Finset S) fun s _ => ((hct s).sub_const (c₀ s)).abs
  refine squeeze_zero_norm (fun n => ?_) (by simpa using hE.div_const (1 - γ))
  rw [Real.norm_eq_abs]
  exact abs_mrpValue_le (hP n) hγ0 hγ1 (fun s => single_le_sum
    (f := fun s => |c n s - c₀ s|) (fun _ _ => abs_nonneg _) (mem_univ s)) s₀

-- Comparison on a closed class. For a row-stochastic `P`, `0 ≤ γ < 1` and a set `C` of states
-- that no state of `C` leaves (`P x x' = 0` for `x ∈ C` and `x' ∉ C`), a function `W` with
-- `c x + γ ∑_{x'} P x x' W x' ≤ W x` for every `x ∈ C` bounds the value from above on `C`: off
-- `C`, CSLibExt's comparison `mrpValue_le` is applied to `W` extended by a large constant.
private theorem mrpValue_le_of_closed {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : P ∈ rowStochastic ℝ S) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (c W : S → ℝ) (C : Set S) (hC : ∀ x ∈ C, ∀ x' ∉ C, P x x' = 0)
    (hW : ∀ x ∈ C, c x + γ * ∑ x', P x x' * W x' ≤ W x) :
    ∀ x ∈ C, mrpValue P hP hγ0 hγ1 c x ≤ W x := by
  classical
  have h1γ : 0 < 1 - γ := by linarith
  set M : ℝ := ∑ x, |W x| + (∑ x, |c x|) / (1 - γ)
  have hcM : ∀ x, c x ≤ (1 - γ) * M := fun x => by
    have h1 : c x ≤ ∑ x, |c x| :=
      (le_abs_self _).trans (single_le_sum (fun x _ => abs_nonneg (c x)) (mem_univ x))
    have h2 : 0 ≤ (1 - γ) * ∑ x, |W x| :=
      mul_nonneg h1γ.le (sum_nonneg fun x _ => abs_nonneg _)
    have h3 : (1 - γ) * M = (1 - γ) * ∑ x, |W x| + ∑ x, |c x| := by
      simp only [M]
      field_simp
    linarith
  have hWM : ∀ x, W x ≤ M := fun x => by
    have h1 : W x ≤ ∑ x, |W x| :=
      (le_abs_self _).trans (single_le_sum (fun x _ => abs_nonneg (W x)) (mem_univ x))
    have h2 : 0 ≤ (∑ x, |c x|) / (1 - γ) :=
      div_nonneg (sum_nonneg fun x _ => abs_nonneg _) h1γ.le
    linarith
  set W' : S → ℝ := fun x => if x ∈ C then W x else M
  have hW'M : ∀ x, W' x ≤ M := fun x => by
    simp only [W']
    split_ifs
    exacts [hWM x, le_rfl]
  have hsum : ∀ x ∈ C, ∑ x', P x x' * W' x' = ∑ x', P x x' * W x' := fun x hx =>
    sum_congr rfl fun x' _ => by
      by_cases hx' : x' ∈ C
      · simp [W', hx']
      · rw [hC x hx x' hx', zero_mul, zero_mul]
  have hle := mrpValue_le hP hγ0 hγ1 (c := c) (V := W') fun x => by
    by_cases hx : x ∈ C
    · simp only [hsum x hx, W', hx, ite_true]
      exact hW x hx
    · have hPM : ∑ x', P x x' * W' x' ≤ M := by
        calc ∑ x', P x x' * W' x' ≤ ∑ x', P x x' * M :=
              sum_le_sum fun x' _ => mul_le_mul_of_nonneg_left (hW'M x')
                (nonneg_of_mem_rowStochastic hP)
          _ = M := by rw [← sum_mul, sum_row_of_mem_rowStochastic hP, one_mul]
      simp only [W', hx, ite_false]
      nlinarith [hcM x, mul_le_mul_of_nonneg_left hPM hγ0]
  intro x hx
  simpa [W', hx] using hle x

-- With the same hypotheses on `P`, `γ` and `C`, a function `W` with
-- `W x ≤ c x + γ ∑_{x'} P x x' W x'` for every `x ∈ C` bounds the value from below on `C`.
private theorem le_mrpValue_of_closed {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : P ∈ rowStochastic ℝ S) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (c W : S → ℝ) (C : Set S) (hC : ∀ x ∈ C, ∀ x' ∉ C, P x x' = 0)
    (hW : ∀ x ∈ C, W x ≤ c x + γ * ∑ x', P x x' * W x') :
    ∀ x ∈ C, W x ≤ mrpValue P hP hγ0 hγ1 c x := by
  intro x hx
  have h := mrpValue_le_of_closed hP hγ0 hγ1 (-c) (-W) C hC (fun x hx => by
    simp only [Pi.neg_apply, mul_neg, sum_neg_distrib]
    linarith [hW x hx]) x hx
  rw [mrpValue_neg, Pi.neg_apply, Pi.neg_apply, neg_le_neg_iff] at h
  exact h

-- With the same hypotheses on `P`, `γ` and `C`, a function `W` with
-- `W x = c x + γ ∑_{x'} P x x' W x'` for every `x ∈ C` is the value on `C`.
private theorem mrpValue_eq_of_closed {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : P ∈ rowStochastic ℝ S) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (c W : S → ℝ) (C : Set S) (hC : ∀ x ∈ C, ∀ x' ∉ C, P x x' = 0)
    (hW : ∀ x ∈ C, W x = c x + γ * ∑ x', P x x' * W x') :
    ∀ x ∈ C, mrpValue P hP hγ0 hγ1 c x = W x := fun x hx =>
  le_antisymm (mrpValue_le_of_closed hP hγ0 hγ1 c W C hC (fun x hx => (hW x hx).ge) x hx)
    (le_mrpValue_of_closed hP hγ0 hγ1 c W C hC (fun x hx => (hW x hx).le) x hx)

section Continuity

variable (θ : Parameters Z aMax) {π : ℕ → Policy Z aMax} {d : ℕ → StdSimplex ℝ (State Z)}
  {π' : Policy Z aMax} {d' : StdSimplex ℝ (State Z)}
  (hπ : ∀ x y, Tendsto (fun n => (π n x).weights y) atTop (𝓝 ((π' x).weights y)))
  (hd : ∀ x, Tendsto (fun n => (d n).weights x) atTop (𝓝 (d'.weights x)))
include hπ hd

-- Along sequences of social states whose weights converge, the masses of activity, the shares
-- `γ` (as `ε > 0`) and the transition weights converge.
private theorem tendsto_stateActivity (s : Infection) (z : Z) :
    Tendsto (fun n => stateActivity (π n) (d n) s z) atTop (𝓝 (stateActivity π' d' s z)) :=
  (hd _).mul (tendsto_finsetSum _ fun y _ => (hπ _ y).const_mul _)

private theorem tendsto_encounterProb (s : Infection) (z : Z) :
    Tendsto (fun n => encounterProb θ (π n) (d n) s z) atTop (𝓝 (encounterProb θ π' d' s z)) :=
  (tendsto_stateActivity hπ hd s z).div
    ((tendsto_finsetSum _ fun s _ => tendsto_stateActivity hπ hd s z).add_const θ.ε)
    (add_pos_of_nonneg_of_pos (activity_nonneg π' d' z) θ.ε_pos).ne'

private theorem tendsto_infectionProb (s : Infection) (z : Z) (a : Fin (aMax + 1))
    (s' : Infection) :
    Tendsto (fun n => infectionProb θ (π n) (d n) s z a s') atTop
      (𝓝 (infectionProb θ π' d' s z a s')) := by
  have h : Tendsto (fun n => escapeProb θ (π n) (d n) z ^ (a : ℕ)) atTop
      (𝓝 (escapeProb θ π' d' z ^ (a : ℕ))) :=
    ((((tendsto_encounterProb θ hπ hd .A z).const_mul θ.βA).const_sub 1).sub
      ((tendsto_encounterProb θ hπ hd .I z).const_mul θ.βI)).pow _
  cases s <;> cases s' <;> simp only [infectionProb] <;>
    first | exact h | exact h.const_sub 1 | exact tendsto_const_nhds

end Continuity

/-! ### The quantities of the disease-free proposition -/

section Rule

variable (θ : Parameters Z aMax)

-- The activation reward `r_act[s, z, a] = o[a] - c[s, z, a]`.
def activationReward (s : Infection) (z : Z) (a : Fin (aMax + 1)) : ℝ := θ.o a - θ.c s z a

-- The best activation reward `r*_act[s, z] = max_a r_act[s, z, a]`.
noncomputable def maxActivationReward (s : Infection) (z : Z) : ℝ :=
  univ.sup' univ_nonempty (activationReward θ s z)

-- The best activation degrees `A*_{s,z} = argmax_a r_act[s, z, a]`.
noncomputable def optimalActivations (s : Infection) (z : Z) : Finset (Fin (aMax + 1)) :=
  univ.filter fun a => activationReward θ s z a = maxActivationReward θ s z

omit [Fintype Z] in
-- `r_act[s, z, a] ≤ r*_act[s, z]`.
theorem activationReward_le_max (s : Infection) (z : Z) (a : Fin (aMax + 1)) :
    activationReward θ s z a ≤ maxActivationReward θ s z :=
  le_sup' (activationReward θ s z) (mem_univ a)

variable [Nonempty Z]

-- The best activation reward over all zones, `r̄_act[s] = max_z r*_act[s, z]`.
noncomputable def bestActivationReward (s : Infection) : ℝ :=
  univ.sup' univ_nonempty (maxActivationReward θ s)

-- The best zones `Z̄_s = argmax_z r*_act[s, z]`.
noncomputable def bestZones (s : Infection) : Finset Z :=
  univ.filter fun z => maxActivationReward θ s z = bestActivationReward θ s

-- The zones `Z⁰_s` whose activation reward deficit `r̄_act[s] - r*_act[s, z]` exceeds
-- `(1 - α) / α * c_mig` (with `x / 0 = 0`).
noncomputable def leaveZones (s : Infection) : Finset Z :=
  univ.filter fun z =>
    (1 - θ.α) / θ.α * θ.cMig < bestActivationReward θ s - maxActivationReward θ s z

-- `r*_act[s, z] ≤ r̄_act[s]`.
theorem maxActivationReward_le_best (s : Infection) (z : Z) :
    maxActivationReward θ s z ≤ bestActivationReward θ s :=
  le_sup' (maxActivationReward θ s) (mem_univ z)

end Rule

-- `α ((1 - α) / α c) = (1 - α) c` for `α > 0`.
private theorem threshold_mul {α c : ℝ} (hα : 0 < α) : α * ((1 - α) / α * c) = (1 - α) * c := by
  field_simp

-- `(1 - α) / α c ≥ 0` for `0 < α < 1` and `c > 0`.
private theorem threshold_nonneg {α c : ℝ} (hα : 0 < α) (hα1 : α < 1) (hc : 0 < c) :
    0 ≤ (1 - α) / α * c :=
  mul_nonneg (div_nonneg (by linarith) hα.le) hc.le

/-! ### Transitions at disease-free distributions -/

section DiseaseFreeTransitions

variable (θ : Parameters Z aMax) {d : StdSimplex ℝ (State Z)}
  (hd : ∀ z, d.weights (.A, z) = 0 ∧ d.weights (.I, z) = 0) (π : Policy Z aMax)
include hd

-- With no mass on `A` and `I`, no contact infects.
theorem escapeProb_eq_one (z : Z) : escapeProb θ π d z = 1 := by
  simp [escapeProb, encounterProb, stateActivity, (hd z).1, (hd z).2]

-- With no mass on `A` and `I`, the infection states `S` and `R` never change.
theorem infectionProb_self {s : Infection} (hs : s = .S ∨ s = .R) (z : Z) (a : Fin (aMax + 1))
    (s' : Infection) : infectionProb θ π d s z a s' = if s' = s then 1 else 0 := by
  rcases hs with rfl | rfl
  · cases s' <;> simp [infectionProb, escapeProb_eq_one θ hd π z]
  · cases s' <;> simp [infectionProb]

-- With no mass on `A` and `I`, the infection-state transitions do not depend on the
-- activation degree.
theorem infectionProb_congr_activation (s : Infection) (z : Z) (a a' : Fin (aMax + 1))
    (s' : Infection) : infectionProb θ π d s z a s' = infectionProb θ π d s z a' s' := by
  cases s <;> cases s' <;> simp [infectionProb, escapeProb_eq_one θ hd π z]

end DiseaseFreeTransitions

section Game

variable [DecidableEq Z]

section RuleValue

variable [Nonempty Z] (θ : Parameters Z aMax)

-- `r*_act[s, z] - c_mig + α r̄_act[s] / (1 - α)` on `Z⁰_s`, and `r*_act[s, z] / (1 - α)` off it.
-- For `α > 0` and `c_mig > 0`, at a distribution with no mass on `A` and `I`, it is the value at
-- `(s, z)`, for `s ∈ {S, R}`, of a policy that follows the rule in `s` (`value_self`): leaving
-- for a best zone on `Z⁰_s`, staying off it.
noncomputable def ruleValue (s : Infection) (z : Z) : ℝ :=
  if z ∈ leaveZones θ s then
    maxActivationReward θ s z - θ.cMig + θ.α * bestActivationReward θ s / (1 - θ.α)
  else maxActivationReward θ s z / (1 - θ.α)

variable {θ}

section Arith

variable (hα : 0 < θ.α) (hc : 0 < θ.cMig)
include hα hc

omit [DecidableEq Z] in
-- For `α > 0` and `c_mig > 0`, no best zone is in `Z⁰_s`: `Z̄_s ∩ Z⁰_s = ∅`.
private theorem not_mem_leaveZones_of_mem_bestZones {s : Infection} {z : Z}
    (hz : z ∈ bestZones θ s) : z ∉ leaveZones θ s := by
  simp only [bestZones, leaveZones, mem_filter, mem_univ, true_and] at hz ⊢
  rw [hz, sub_self, not_lt]
  exact threshold_nonneg hα θ.α_lt_one hc

-- For `α > 0` and `c_mig > 0`, `ruleValue` at a best zone is `r̄_act[s] / (1 - α)`.
private theorem ruleValue_of_mem_bestZones {s : Infection} {z : Z} (hz : z ∈ bestZones θ s) :
    ruleValue θ s z = bestActivationReward θ s / (1 - θ.α) := by
  rw [ruleValue, ite_eq_right (not_mem_leaveZones_of_mem_bestZones hα hc hz)]
  simp only [bestZones, mem_filter, mem_univ, true_and] at hz
  rw [hz]

omit hα in
-- For `c_mig > 0`, `ruleValue θ s z ≤ r̄_act[s] / (1 - α)`.
private theorem ruleValue_le (s : Infection) (z : Z) :
    ruleValue θ s z ≤ bestActivationReward θ s / (1 - θ.α) := by
  have h1α : 0 < 1 - θ.α := by linarith [θ.α_lt_one]
  have hb := maxActivationReward_le_best θ s z
  rw [ruleValue]
  split_ifs
  · rw [← sub_nonneg]
    have e : bestActivationReward θ s / (1 - θ.α) - (maxActivationReward θ s z - θ.cMig +
        θ.α * bestActivationReward θ s / (1 - θ.α)) =
        bestActivationReward θ s - maxActivationReward θ s z + θ.cMig := by
      field_simp
      ring
    rw [e]
    linarith
  · exact div_le_div_of_nonneg_right hb h1α.le

-- For `α > 0` and `c_mig > 0`, an action `y` that the rule allows in `(s, z)` (an activation
-- degree in `A*_{s,z}`, and a destination in `Z̄_s` if `z ∈ Z⁰_s` and `z` otherwise) earns
-- `ruleValue θ s z`: today's activation and migration reward plus `α` times `ruleValue` at the
-- destination.
private theorem ruleValue_eq (s : Infection) (z : Z) (y : Action Z aMax)
    (hy₁ : y.1 ∈ optimalActivations θ s z) (hy₂ : z ∈ leaveZones θ s → y.2 ∈ bestZones θ s)
    (hy₃ : z ∉ leaveZones θ s → y.2 = z) :
    activationReward θ s z y.1 - (if y.2 = z then 0 else θ.cMig) + θ.α * ruleValue θ s y.2 =
      ruleValue θ s z := by
  have h1α : 0 < 1 - θ.α := by linarith [θ.α_lt_one]
  simp only [optimalActivations, mem_filter, mem_univ, true_and] at hy₁
  rw [hy₁]
  by_cases hz : z ∈ leaveZones θ s
  · have hb := hy₂ hz
    have hne : y.2 ≠ z := fun h => not_mem_leaveZones_of_mem_bestZones hα hc (h ▸ hb) hz
    rw [ite_eq_right hne, ruleValue_of_mem_bestZones hα hc hb, ruleValue, ite_eq_left hz,
      mul_div_assoc']
  · rw [hy₃ hz, ite_eq_left rfl, ruleValue, ite_eq_right hz]
    field_simp
    ring

-- For `α > 0` and `c_mig > 0`, every action `y'` in `(s, z)` earns at most `ruleValue θ s z`,
-- counting today's activation and migration reward plus `α` times `ruleValue` at the
-- destination.
private theorem le_ruleValue (s : Infection) (z : Z) (y' : Action Z aMax) :
    activationReward θ s z y'.1 - (if y'.2 = z then 0 else θ.cMig) + θ.α * ruleValue θ s y'.2 ≤
      ruleValue θ s z := by
  have h1α : 0 < 1 - θ.α := by linarith [θ.α_lt_one]
  have ha := activationReward_le_max θ s z y'.1
  have hbest := maxActivationReward_le_best θ s z
  have ht : θ.α * ((1 - θ.α) / θ.α * θ.cMig) = (1 - θ.α) * θ.cMig := threshold_mul hα
  -- the zone part is at most `ruleValue θ s z - r*_act[s, z]`
  suffices h : -(if y'.2 = z then 0 else θ.cMig) + θ.α * ruleValue θ s y'.2 ≤
      ruleValue θ s z - maxActivationReward θ s z by linarith
  have hbound : -θ.cMig + θ.α * ruleValue θ s y'.2 ≤
      -θ.cMig + θ.α * bestActivationReward θ s / (1 - θ.α) := by
    rw [mul_div_assoc]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (ruleValue_le hc s y'.2) hα.le) _
  by_cases hz : z ∈ leaveZones θ s
  · have hz' : (1 - θ.α) / θ.α * θ.cMig <
        bestActivationReward θ s - maxActivationReward θ s z := by
      simpa only [leaveZones, mem_filter, mem_univ, true_and] using hz
    have hgap : (1 - θ.α) * θ.cMig ≤
        θ.α * (bestActivationReward θ s - maxActivationReward θ s z) := by
      rw [← ht]
      exact mul_le_mul_of_nonneg_left hz'.le hα.le
    have hR : ruleValue θ s z - maxActivationReward θ s z =
        -θ.cMig + θ.α * bestActivationReward θ s / (1 - θ.α) := by
      rw [ruleValue, ite_eq_left hz]
      ring
    rw [hR]
    split_ifs with hy
    · rw [hy, ruleValue, ite_eq_left hz, ← sub_nonneg]
      have e : -θ.cMig + θ.α * bestActivationReward θ s / (1 - θ.α) - (-0 + θ.α *
          (maxActivationReward θ s z - θ.cMig + θ.α * bestActivationReward θ s / (1 - θ.α))) =
          θ.α * (bestActivationReward θ s - maxActivationReward θ s z) - (1 - θ.α) * θ.cMig := by
        field_simp
        ring
      rw [e]
      linarith
    · exact hbound
  · have hz' : bestActivationReward θ s - maxActivationReward θ s z ≤
        (1 - θ.α) / θ.α * θ.cMig := by
      simpa only [leaveZones, mem_filter, mem_univ, true_and, not_lt] using hz
    have hgap : θ.α * (bestActivationReward θ s - maxActivationReward θ s z) ≤
        (1 - θ.α) * θ.cMig := by
      rw [← ht]
      exact mul_le_mul_of_nonneg_left hz' hα.le
    have hR : ruleValue θ s z - maxActivationReward θ s z =
        θ.α * maxActivationReward θ s z / (1 - θ.α) := by
      rw [ruleValue, ite_eq_right hz]
      field_simp
      ring
    rw [hR]
    split_ifs with hy
    · rw [hy, ruleValue, ite_eq_right hz]
      field_simp
      linarith
    · refine hbound.trans ?_
      rw [← sub_nonneg]
      have e : θ.α * maxActivationReward θ s z / (1 - θ.α) -
          (-θ.cMig + θ.α * bestActivationReward θ s / (1 - θ.α)) =
          ((1 - θ.α) * θ.cMig - θ.α * (bestActivationReward θ s - maxActivationReward θ s z)) /
            (1 - θ.α) := by
        field_simp
        ring
      rw [e]
      exact div_nonneg (by linarith) h1α.le

end Arith

end RuleValue

/-- **The Markov decision process of the SAIR activation–migration game at a social state.** At
the social state `(π, d)`, the decision process of one agent, with states `(s, z)` and actions
`(a, z̃)` (an activation degree and a destination zone), as a
`Cslib.Algorithms.Lean.MarkovDecision.MDP`: action `(a, z̃)` in state `(s, z)` earns
`r[s, z, a, z̃] = o[a] - c[s, z, a] - c_mig 1{z̃ ≠ z} - c_dis 1{s = I}` and leads to `(s', z')`
with weight `p[s', z' | s, z, a, z̃](π, d) = P[s' | s, z, a](π, d) 1{z' = z̃}`, where
`P[s' | s, z, a](π, d)` is `infectionProb θ π d s z a s'`.

Source: E. Elokda, S. Bolognani, A. R. Hota, "A Dynamic Population Model of Strategic Interaction
and Migration under Epidemic Risk", arXiv:2109.03182 (2021), Section II.C, equation (2) and the zone
transitions after it, and Section II.D, equation (5) and the rewards defined there. -/
noncomputable def mdp (θ : Parameters Z aMax) (π : Policy Z aMax) (d : StdSimplex ℝ (State Z)) :
    Cslib.Algorithms.Lean.MarkovDecision.MDP (State Z) (Action Z aMax) ℝ where
  reward x y := θ.o y.1 - θ.c x.1 x.2 y.1 - (if y.2 = x.2 then 0 else θ.cMig) -
    (if x.1 = .I then θ.cDis else 0)
  prob x y x' := infectionProb θ π d x.1 x.2 y.1 x'.1 * (if x'.2 = y.2 then 1 else 0)

section Stochastic

variable (θ : Parameters Z aMax) (π : Policy Z aMax) (d : StdSimplex ℝ (State Z))

-- The decision process at every social state is stochastic.
theorem mdp_stochastic : (mdp θ π d).Stochastic := by
  refine ⟨fun x y x' => mul_nonneg (infectionProb_nonneg θ π d _ _ _ _) ?_, fun x y => ?_⟩
  · split_ifs <;> norm_num
  · simp only [mdp]
    rw [Fintype.sum_prod_type]
    simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
    exact sum_infectionProb θ π d _ _ _

end Stochastic

/-- **Value of a policy in the SAIR activation–migration game.** At the social state `(π, d)`,
the value `V(π, d)` of the agent states: CSLibExt's `stochValue` of `π` in `mdp θ π d` with
discount `α`, which is the value (`mrpValue`) of the Markov reward process with transition matrix
`P[s⁺, z⁺ | s, z](π, d) = ∑_{a, z̃} π[a, z̃ | s, z] p[s⁺, z⁺ | s, z, a, z̃](π, d)`
(`policyKernel`) and reward `R[s, z](π) = ∑_{a, z̃} π[a, z̃ | s, z] r[s, z, a, z̃]`
(`policyReward`), defined there as the fixed point of `V ↦ R(π) + α P(π, d) V`.

Source: E. Elokda, S. Bolognani, A. R. Hota, "A Dynamic Population Model of Strategic Interaction
and Migration under Epidemic Risk", arXiv:2109.03182 (2021), Section II.C, equation (1) (the matrix
`P`), and Section II.E (`R`, and `V` by its recursion and equation (6)). -/
noncomputable def value (θ : Parameters Z aMax) (π : Policy Z aMax) (d : StdSimplex ℝ (State Z)) :
    State Z → ℝ :=
  stochValue (mdp θ π d) θ.α (mdp_stochastic θ π d) θ.α_nonneg θ.α_lt_one π

/-- **Single-stage deviation reward in the SAIR activation–migration game.** At the social state
`(π, d)`, the reward
`Q[s, z, a, z̃](π, d) = r[s, z, a, z̃] + α ∑_{s⁺, z⁺} p[s⁺, z⁺ | s, z, a, z̃](π, d) V[s⁺, z⁺](π, d)`
of action `(a, z̃)` in state `(s, z)`, with `V = value θ π d`: CSLibExt's `stochQValue` of `π` in
`mdp θ π d` with discount `α`, which is the `qValue` of `V`.

Source: E. Elokda, S. Bolognani, A. R. Hota, "A Dynamic Population Model of Strategic Interaction
and Migration under Epidemic Risk", arXiv:2109.03182 (2021), Section II.E, equation (7). -/
noncomputable def deviationReward (θ : Parameters Z aMax) (π : Policy Z aMax)
    (d : StdSimplex ℝ (State Z)) (x : State Z) (y : Action Z aMax) : ℝ :=
  stochQValue (mdp_stochastic θ π d) θ.α_nonneg θ.α_lt_one π x y

/-- **Best responses in the SAIR activation–migration game.** At the social state `(π, d)` and
the agent state `(s, z)`, the set `B_{s,z}(π, d)` of the probability vectors `σ` over the actions
with `∑_{a, z̃} (σ[a, z̃] - σ'[a, z̃]) Q[s, z, a, z̃](π, d) ≥ 0` for every probability vector `σ'`
over the actions, where `Q` is `deviationReward θ π d`.

Source: E. Elokda, S. Bolognani, A. R. Hota, "A Dynamic Population Model of Strategic Interaction
and Migration under Epidemic Risk", arXiv:2109.03182 (2021), Section III, Definition 1, equation
(8). -/
def bestResponse (θ : Parameters Z aMax) (π : Policy Z aMax) (d : StdSimplex ℝ (State Z))
    (x : State Z) : Set (StdSimplex ℝ (Action Z aMax)) :=
  {σ | ∀ σ' : StdSimplex ℝ (Action Z aMax),
    0 ≤ ∑ y, (σ.weights y - σ'.weights y) * deviationReward θ π d x y}

/-- **Stationary equilibrium of the SAIR activation–migration game.** A social state `(π, d)`,
a policy `π` (any probability vector over the actions in each agent state) and a probability
vector `d` over the agent states, with `π[· | s, z] ∈ B_{s,z}(π, d)` (`bestResponse`) for every
agent state `(s, z)` and `d = d P(π, d)`, that is
`d[s⁺, z⁺] = ∑_{s, z} d[s, z] P[s⁺, z⁺ | s, z](π, d)` for every `(s⁺, z⁺)`, where `P(π, d)` is
`policyKernel (mdp θ π d) π`. The policy need not satisfy `SharesUnawarePolicy`.

Source: E. Elokda, S. Bolognani, A. R. Hota, "A Dynamic Population Model of Strategic Interaction
and Migration under Epidemic Risk", arXiv:2109.03182 (2021), Section III, Definition 2, conditions
(SE.1) and (SE.2). The source's policies also satisfy `π[· | S, z] = π[· | A, z] = π[· | U, z]`
(Section II.B), which this definition does not require. -/
def IsStationaryEquilibrium (θ : Parameters Z aMax) (π : Policy Z aMax)
    (d : StdSimplex ℝ (State Z)) : Prop :=
  (∀ x, π x ∈ bestResponse θ π d x) ∧
    ∀ x', d.weights x' = ∑ x, d.weights x * policyKernel (mdp θ π d) π x x'

/-- **Policies shared by the agents without symptoms in the SAIR activation–migration game.** A
policy `π` with `π[· | A, z] = π[· | S, z]` and `π[· | U, z] = π[· | S, z]` for every zone `z`:
agents who have never shown symptoms act alike.

Source: E. Elokda, S. Bolognani, A. R. Hota, "A Dynamic Population Model of Strategic Interaction
and Migration under Epidemic Risk", arXiv:2109.03182 (2021), Section II.B. -/
def SharesUnawarePolicy (π : Policy Z aMax) : Prop :=
  ∀ z, π (.A, z) = π (.S, z) ∧ π (.U, z) = π (.S, z)

section Values

variable (θ : Parameters Z aMax) (π : Policy Z aMax) (d : StdSimplex ℝ (State Z))

-- The Bellman equation: `V[x] = ∑_y π[y | x] Q[x, y]`.
theorem value_eq (x : State Z) :
    value θ π d x = ∑ y, π.prob x y * deviationReward θ π d x y :=
  stochValue_eq (mdp_stochastic θ π d) θ.α_nonneg θ.α_lt_one π x

-- The deviation reward in terms of the infection-state transitions:
-- `Q[(s, z), (a, z̃)] = r[(s, z), (a, z̃)] + α ∑_{s⁺} P[s⁺ | s, z, a] V[s⁺, z̃]`.
theorem deviationReward_eq (x : State Z) (y : Action Z aMax) :
    deviationReward θ π d x y = (mdp θ π d).reward x y +
      θ.α * ∑ s', infectionProb θ π d x.1 x.2 y.1 s' * value θ π d (s', y.2) := by
  change Cslib.Algorithms.Lean.MarkovDecision.qValue (mdp θ π d) θ.α (value θ π d) x y = _
  simp only [Cslib.Algorithms.Lean.MarkovDecision.qValue, mdp, Fintype.sum_prod_type, mul_ite,
    mul_one, mul_zero, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]

-- Best responses are the probability vectors that put mass only on maximizers of `Q[x, ·]`.
theorem mem_bestResponse_iff (x : State Z) (σ : StdSimplex ℝ (Action Z aMax)) :
    σ ∈ bestResponse θ π d x ↔ ∀ y, σ.weights y ≠ 0 → ∀ y',
      deviationReward θ π d x y' ≤ deviationReward θ π d x y := by
  have key : σ ∈ bestResponse θ π d x ↔ IsMeanFieldEquilibrium
      (fun _ y => -deviationReward θ π d x y) (fun y => σ.weights y) := by
    constructor
    · intro h
      refine ⟨weights_isProb σ, fun m' hm' => ?_⟩
      have := h (StdSimplex.ofWeights m' hm'.1 hm'.2)
      simp only [StdSimplex.ofWeights_weights, sub_mul, sum_sub_distrib, sub_nonneg] at this
      simp only [neg_mul, sum_neg_distrib, neg_le_neg_iff]
      simpa only [mul_comm] using this
    · rintro ⟨-, h⟩ σ'
      have := h (fun y => σ'.weights y) (weights_isProb σ')
      simp only [neg_mul, sum_neg_distrib, neg_le_neg_iff] at this
      simp only [sub_mul, sum_sub_distrib, sub_nonneg]
      simpa only [mul_comm] using this
  rw [key, isMeanFieldEquilibrium_iff]
  simp only [neg_le_neg_iff]
  exact ⟨fun h => h.2, fun h => ⟨weights_isProb σ, h⟩⟩

-- Best responses are the probability vectors whose expected `Q[x, ·]` is at least every
-- `Q[x, y']`.
theorem mem_bestResponse_iff_forall_le (x : State Z) (σ : StdSimplex ℝ (Action Z aMax)) :
    σ ∈ bestResponse θ π d x ↔ ∀ y',
      deviationReward θ π d x y' ≤ ∑ y, σ.weights y * deviationReward θ π d x y := by
  constructor
  · intro h y'
    have := h (StdSimplex.single y')
    simp only [StdSimplex.weights_single, sub_mul, sum_sub_distrib, sub_nonneg,
      Finsupp.single_apply, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true] at this
    exact this
  · intro h σ'
    simp only [sub_mul, sum_sub_distrib, sub_nonneg]
    calc ∑ y, σ'.weights y * deviationReward θ π d x y
        ≤ ∑ y, σ'.weights y * ∑ y, σ.weights y * deviationReward θ π d x y :=
          sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h y) (σ'.weights_nonneg y)
      _ = ∑ y, σ.weights y * deviationReward θ π d x y := by
          rw [← sum_mul, σ'.total_of_fintype, one_mul]

-- The value is `(I - α P(π, d))⁻¹ R(π)`, the vector form (6) of the source.
theorem value_eq_inv_mulVec :
    value θ π d = (1 - θ.α • policyKernel (mdp θ π d) π)⁻¹ *ᵥ policyReward (mdp θ π d) π := by
  have hP := policyKernel_mem (mdp_stochastic θ π d) π
  set P := policyKernel (mdp θ π d) π
  set M : Matrix (State Z) (State Z) ℝ := 1 - θ.α • P
  have hM : ∀ v : State Z → ℝ, ∀ x, (M *ᵥ v) x = v x - θ.α * ∑ x', P x x' * v x' := by
    intro v x
    simp only [M, Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply,
      Matrix.smul_apply, smul_eq_mul, sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul,
      sum_ite_eq, mem_univ, ite_true, mul_assoc, ← mul_sum]
  have hMV : M *ᵥ value θ π d = policyReward (mdp θ π d) π := by
    funext x
    rw [hM]
    have h := mrpValue_eq hP θ.α_nonneg θ.α_lt_one (policyReward (mdp θ π d) π) x
    change value θ π d x = _ + θ.α * ∑ x', P x x' * value θ π d x' at h
    linarith
  have hinj : Function.Injective M.mulVec := by
    intro v w hvw
    have h0 : ∀ x, (v - w) x = 0 + θ.α * ∑ x', P x x' * (v - w) x' := by
      intro x
      have h := congrFun hvw x
      rw [hM, hM] at h
      simp only [Pi.sub_apply, mul_sub, sum_sub_distrib]
      linarith
    have h1 := eq_mrpValue hP θ.α_nonneg θ.α_lt_one (c := fun _ => 0) h0
    rw [mrpValue_const, zero_div] at h1
    exact sub_eq_zero.1 h1
  have hunit : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).1
    (Matrix.mulVec_injective_iff_isUnit.1 hinj)
  rw [← hMV, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hunit, Matrix.one_mulVec]

-- Recovered agents stay recovered.
theorem policyKernel_recovered (z : Z) {x' : State Z} (hx' : x'.1 ≠ .R) :
    policyKernel (mdp θ π d) π (.R, z) x' = 0 := by
  refine sum_eq_zero fun y _ => ?_
  obtain ⟨s', z'⟩ := x'
  cases s' <;> simp_all [mdp, infectionProb]

-- The value of a recovered agent lies in `[lo / (1 - α), hi / (1 - α)]` when every reward of a
-- recovered agent lies in `[lo, hi]`.
theorem value_recovered_mem_Icc {lo hi : ℝ} (hlo : ∀ z y, lo ≤ (mdp θ π d).reward (.R, z) y)
    (hhi : ∀ z y, (mdp θ π d).reward (.R, z) y ≤ hi) (z : Z) :
    value θ π d (.R, z) ∈ Set.Icc (lo / (1 - θ.α)) (hi / (1 - θ.α)) := by
  have hP := policyKernel_mem (mdp_stochastic θ π d) π
  have h1α : 0 < 1 - θ.α := by linarith [θ.α_lt_one]
  have hC : ∀ x ∈ {x : State Z | x.1 = .R}, ∀ x' ∉ {x : State Z | x.1 = .R},
      policyKernel (mdp θ π d) π x x' = 0 := by
    rintro ⟨s, z₁⟩ hs x' hx'
    simp only [Set.mem_ofPred_eq] at hs hx'
    subst hs
    exact policyKernel_recovered θ π d z₁ hx'
  have hconst : ∀ k : ℝ, ∀ x, policyReward (mdp θ π d) π x + θ.α * ∑ x',
      policyKernel (mdp θ π d) π x x' * (fun _ => k / (1 - θ.α)) x' =
        policyReward (mdp θ π d) π x + θ.α * (k / (1 - θ.α)) := by
    intro k x
    rw [← sum_mul, sum_row_of_mem_rowStochastic hP x, one_mul]
  have hk : ∀ k : ℝ, k + θ.α * (k / (1 - θ.α)) = k / (1 - θ.α) := by
    intro k
    field_simp
    ring
  have hR : ∀ z₁, lo ≤ policyReward (mdp θ π d) π (.R, z₁) ∧
      policyReward (mdp θ π d) π (.R, z₁) ≤ hi := by
    intro z₁
    constructor
    · calc lo = ∑ y, π.prob (.R, z₁) y * lo := by rw [← sum_mul, π.sum_prob, one_mul]
        _ ≤ _ := sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hlo z₁ y) (π.prob_nonneg _ _)
    · calc policyReward (mdp θ π d) π (.R, z₁) ≤ ∑ y, π.prob (.R, z₁) y * hi :=
            sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hhi z₁ y) (π.prob_nonneg _ _)
        _ = hi := by rw [← sum_mul, π.sum_prob, one_mul]
  constructor
  · refine le_mrpValue_of_closed hP θ.α_nonneg θ.α_lt_one _ (fun _ => lo / (1 - θ.α)) _ hC
      (fun x hx => ?_) (.R, z) rfl
    obtain ⟨s, z₁⟩ := x
    simp only [Set.mem_ofPred_eq] at hx
    subst hx
    rw [hconst]
    linarith [hk lo, (hR z₁).1]
  · refine mrpValue_le_of_closed hP θ.α_nonneg θ.α_lt_one _ (fun _ => hi / (1 - θ.α)) _ hC
      (fun x hx => ?_) (.R, z) rfl
    obtain ⟨s, z₁⟩ := x
    simp only [Set.mem_ofPred_eq] at hx
    subst hx
    rw [hconst]
    linarith [hk hi, (hR z₁).2]

end Values

section ContinuityMDP

variable (θ : Parameters Z aMax) {π : ℕ → Policy Z aMax} {d : ℕ → StdSimplex ℝ (State Z)}
  {π' : Policy Z aMax} {d' : StdSimplex ℝ (State Z)}
  (hπ : ∀ x y, Tendsto (fun n => (π n x).weights y) atTop (𝓝 ((π' x).weights y)))
  (hd : ∀ x, Tendsto (fun n => (d n).weights x) atTop (𝓝 (d'.weights x)))
include hπ hd

-- Along the same sequences, the matrices `P`, the values, the deviation rewards and the next
-- distributions converge.
private theorem tendsto_policyKernel (x x' : State Z) :
    Tendsto (fun n => policyKernel (mdp θ (π n) (d n)) (π n) x x') atTop
      (𝓝 (policyKernel (mdp θ π' d') π' x x')) :=
  tendsto_finsetSum _ fun y _ => (hπ x y).mul
    ((tendsto_infectionProb θ hπ hd _ _ _ _).mul_const _)

private theorem tendsto_value (x : State Z) :
    Tendsto (fun n => value θ (π n) (d n) x) atTop (𝓝 (value θ π' d' x)) :=
  tendsto_mrpValue_matrix_reward (fun n => policyKernel_mem (mdp_stochastic θ (π n) (d n)) (π n))
    (policyKernel_mem (mdp_stochastic θ π' d') π') θ.α_nonneg θ.α_lt_one
    (tendsto_policyKernel θ hπ hd)
    (fun x => tendsto_finsetSum _ fun y _ => (hπ x y).mul_const _) x

private theorem tendsto_deviationReward (x : State Z) (y : Action Z aMax) :
    Tendsto (fun n => deviationReward θ (π n) (d n) x y) atTop
      (𝓝 (deviationReward θ π' d' x y)) :=
  tendsto_const_nhds.add ((tendsto_finsetSum _ fun x' _ =>
    ((tendsto_infectionProb θ hπ hd _ _ _ _).mul_const _).mul
      (tendsto_value θ hπ hd x')).const_mul θ.α)

private theorem tendsto_nextDist (x' : State Z) :
    Tendsto (fun n => ∑ x, (d n).weights x * policyKernel (mdp θ (π n) (d n)) (π n) x x')
      atTop (𝓝 (∑ x, d'.weights x * policyKernel (mdp θ π' d') π' x x')) :=
  tendsto_finsetSum _ fun x _ => (hd x).mul (tendsto_policyKernel θ hπ hd x x')

end ContinuityMDP

/-! ### Existence of stationary equilibria -/

section Existence

variable (θ : Parameters Z aMax)

-- With at least one zone, a stationary equilibrium exists over all policies: Kakutani's theorem
-- for the map `(π, d) ↦ (∏ₓ B_x(π, d), {d P(π, d)})`.
private theorem exists_isStationaryEquilibrium [Nonempty Z] :
    ∃ (π : Policy Z aMax) (d : StdSimplex ℝ (State Z)), IsStationaryEquilibrium θ π d := by
  obtain ⟨π, d, -, hBR, hd⟩ := exists_fixedPoint (∅ : Set (State Z)) (fun _ => StdSimplex.single
    (0, Classical.arbitrary Z)) (deviationReward θ)
    (fun π d x' => ∑ x, d.weights x * policyKernel (mdp θ π d) π x x')
    (fun π d => nonneg_vecMul_of_mem_rowStochastic (policyKernel_mem (mdp_stochastic θ π d) π)
      fun x => d.weights_nonneg x)
    (fun π d => by
      have h := vecMul_dotProduct_one_eq_one_rowStochastic (x := ⇑d.weights)
        (policyKernel_mem (mdp_stochastic θ π d) π)
        (by simp only [dotProduct, Pi.one_apply, mul_one, d.total_of_fintype])
      simpa only [dotProduct, Matrix.vecMul, Pi.one_apply, mul_one] using h)
    (fun _ _ _ _ hπ hd => tendsto_deviationReward θ hπ hd)
    (fun _ _ _ _ hπ hd => tendsto_nextDist θ hπ hd)
  exact ⟨π, d, fun x => (mem_bestResponse_iff_forall_le θ π d x (π x)).2
    (hBR x (Set.notMem_empty x)), hd⟩

end Existence

/-! ### Disease-free stationary equilibria -/

section DiseaseFree

-- The rule of the proposition in infection state `s`: agents use only activation degrees in
-- `A*_{s,z}`, leave a zone of `Z⁰_s` for a zone of `Z̄_s`, and stay in the other zones.
def FollowsRule [Nonempty Z] (θ : Parameters Z aMax) (π : Policy Z aMax) (s : Infection) :
    Prop :=
  ∀ z y, (π (s, z)).weights y ≠ 0 → y.1 ∈ optimalActivations θ s z ∧
    (z ∈ leaveZones θ s → y.2 ∈ bestZones θ s) ∧ (z ∉ leaveZones θ s → y.2 = z)

variable (θ : Parameters Z aMax)

-- Out of `(s, z)` with `s ∈ {S, R}`, at a distribution with no mass on `A` and `I`, agents keep
-- their infection state and move as their policy says.
theorem policyKernel_self {d : StdSimplex ℝ (State Z)}
    (hd : ∀ z, d.weights (.A, z) = 0 ∧ d.weights (.I, z) = 0) (π : Policy Z aMax)
    {s : Infection} (hs : s = .S ∨ s = .R) (z : Z) (x' : State Z) :
    policyKernel (mdp θ π d) π (s, z) x' =
      if x'.1 = s then ∑ a, π.prob (s, z) (a, x'.2) else 0 := by
  simp only [policyKernel, mdp, infectionProb_self θ hd π hs]
  split_ifs with h
  · simp only [mul_ite, mul_one, mul_zero, Fintype.sum_prod_type, sum_ite_eq, mem_univ, ite_true]
  · simp

omit [Fintype Z] in
-- If the policy at `(s, z)` charges only actions with destination `z`, its mass on the actions
-- with destination `z'` is `1` for `z' = z` and `0` otherwise.
private theorem sum_prob_stay [Finite Z] {π : Policy Z aMax} {s : Infection} {z : Z}
    (hstay : ∀ y, (π (s, z)).weights y ≠ 0 → y.2 = z) (z' : Z) :
    ∑ a, π.prob (s, z) (a, z') = if z' = z then 1 else 0 := by
  have := Fintype.ofFinite Z
  split_ifs with h
  · subst h
    rw [← π.sum_prob (s, z'), Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ =>
      (sum_eq_single (f := fun z₁ => π.prob (s, z') (a, z₁)) z' (fun z₁ _ hz₁ => ?_)
        fun h => absurd (mem_univ z') h).symm
    by_contra hne
    exact hz₁ (hstay (a, z₁) hne)
  · exact sum_eq_zero fun a _ => by_contra fun hne => h (hstay (a, z') hne)

variable [Nonempty Z] (hα : 0 < θ.α) (hc : 0 < θ.cMig)

include hα hc in
-- For `α > 0` and `c_mig > 0`, at a distribution with no mass on `A` and `I`, the value of a
-- policy that follows the rule in `s ∈ {S, R}` is `ruleValue θ s z` at `(s, z)`.
theorem value_self {d : StdSimplex ℝ (State Z)}
    (hd : ∀ z, d.weights (.A, z) = 0 ∧ d.weights (.I, z) = 0) {π : Policy Z aMax}
    {s : Infection} (hs : s = .S ∨ s = .R) (hπ : FollowsRule θ π s) (z : Z) :
    value θ π d (s, z) = ruleValue θ s z := by
  have hC : ∀ x ∈ {x : State Z | x.1 = s}, ∀ x' ∉ {x : State Z | x.1 = s},
      policyKernel (mdp θ π d) π x x' = 0 := by
    rintro ⟨s₁, z₁⟩ h₁ x' h'
    simp only [Set.mem_ofPred_eq] at h₁ h'
    subst h₁
    rw [policyKernel_self θ hd π hs, ite_eq_right h']
  refine mrpValue_eq_of_closed (policyKernel_mem (mdp_stochastic θ π d) π) θ.α_nonneg
    θ.α_lt_one (policyReward (mdp θ π d) π) (fun x => ruleValue θ s x.2) {x | x.1 = s} hC ?_
    (s, z) rfl
  rintro ⟨s₁, z₁⟩ h₁
  simp only [Set.mem_ofPred_eq] at h₁
  subst h₁
  rw [← sum_prob_mul_qValue]
  have hq : ∀ y, Cslib.Algorithms.Lean.MarkovDecision.qValue (mdp θ π d) θ.α
      (fun x => ruleValue θ s₁ x.2) (s₁, z₁) y =
      activationReward θ s₁ z₁ y.1 - (if y.2 = z₁ then 0 else θ.cMig) +
        θ.α * ruleValue θ s₁ y.2 := by
    intro y
    simp only [Cslib.Algorithms.Lean.MarkovDecision.qValue, mdp, Fintype.sum_prod_type,
      mul_ite, mul_one, mul_zero, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true,
      ← sum_mul, sum_infectionProb, one_mul, activationReward]
    rcases hs with rfl | rfl <;> simp
  simp only [hq]
  rw [← mul_one (ruleValue θ s₁ z₁), ← π.sum_prob (s₁, z₁), mul_sum]
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : π.prob (s₁, z₁) y = 0
  · simp [hy]
  · obtain ⟨h₁, h₂, h₃⟩ := hπ z₁ y hy
    rw [ruleValue_eq hα hc s₁ z₁ y h₁ h₂ h₃, mul_comm]

include hα hc in
-- For `α > 0` and `c_mig > 0`, at a distribution with no mass on `A` and `I`, a policy that
-- follows the rule in `s ∈ {S, R}` is a best response at every `(s, z)`.
theorem mem_bestResponse_self {d : StdSimplex ℝ (State Z)}
    (hd : ∀ z, d.weights (.A, z) = 0 ∧ d.weights (.I, z) = 0) {π : Policy Z aMax}
    {s : Infection} (hs : s = .S ∨ s = .R) (hπ : FollowsRule θ π s) (z : Z) :
    π (s, z) ∈ bestResponse θ π d (s, z) := by
  have hQ : ∀ y, deviationReward θ π d (s, z) y = activationReward θ s z y.1 -
      (if y.2 = z then 0 else θ.cMig) + θ.α * ruleValue θ s y.2 := by
    intro y
    rw [deviationReward_eq]
    simp only [infectionProb_self θ hd π hs, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ,
      ite_true, value_self θ hα hc hd hs hπ, mdp, activationReward]
    rcases hs with rfl | rfl <;> simp
  rw [mem_bestResponse_iff]
  intro y hy y'
  obtain ⟨h₁, h₂, h₃⟩ := hπ z y hy
  rw [hQ, hQ, ruleValue_eq hα hc s z y h₁ h₂ h₃]
  exact le_ruleValue hα hc s z y'

omit [Nonempty Z] in
-- At a distribution with no mass on `A` and `I`, every best response uses only activation
-- degrees in `A*_{s,z}`, in every agent state.
theorem mem_optimalActivations_of_mem_bestResponse {d : StdSimplex ℝ (State Z)}
    (hd : ∀ z, d.weights (.A, z) = 0 ∧ d.weights (.I, z) = 0) (π : Policy Z aMax)
    (x : State Z) {σ : StdSimplex ℝ (Action Z aMax)} (hσ : σ ∈ bestResponse θ π d x)
    {y : Action Z aMax} (hy : σ.weights y ≠ 0) : y.1 ∈ optimalActivations θ x.1 x.2 := by
  rw [mem_bestResponse_iff] at hσ
  have hle : ∀ a', activationReward θ x.1 x.2 a' ≤ activationReward θ x.1 x.2 y.1 := by
    intro a'
    have h := hσ y hy (a', y.2)
    rw [deviationReward_eq, deviationReward_eq] at h
    have hsum : ∑ s', infectionProb θ π d x.1 x.2 a' s' * value θ π d (s', y.2) =
        ∑ s', infectionProb θ π d x.1 x.2 y.1 s' * value θ π d (s', y.2) :=
      sum_congr rfl fun s' _ => by rw [infectionProb_congr_activation θ hd π x.1 x.2 a' y.1]
    simp only [hsum, mdp] at h
    simp only [activationReward]
    linarith
  simp only [optimalActivations, mem_filter, mem_univ, true_and]
  exact le_antisymm (activationReward_le_max θ _ _ _) (sup'_le _ _ fun a' _ => hle a')

omit [Nonempty Z] in
-- The distribution `d` is stationary under `π` when it puts no mass on `A`, `I`, `U`, and the
-- policy in `S` and `R` charges only actions that stay put wherever `d` puts mass.
theorem stationary_of_stay {d : StdSimplex ℝ (State Z)}
    (hd : ∀ z, d.weights (.A, z) = 0 ∧ d.weights (.I, z) = 0 ∧ d.weights (.U, z) = 0)
    {π : Policy Z aMax}
    (hstay : ∀ s, s = .S ∨ s = .R → ∀ z, d.weights (s, z) ≠ 0 → ∀ y,
      (π (s, z)).weights y ≠ 0 → y.2 = z) (x' : State Z) :
    d.weights x' = ∑ x, d.weights x * policyKernel (mdp θ π d) π x x' := by
  have hd' : ∀ z, d.weights (.A, z) = 0 ∧ d.weights (.I, z) = 0 :=
    fun z => ⟨(hd z).1, (hd z).2.1⟩
  have hrow : ∀ s, s = .S ∨ s = .R → ∀ z,
      d.weights (s, z) * policyKernel (mdp θ π d) π (s, z) x' =
        if x'.1 = s ∧ x'.2 = z then d.weights (s, z) else 0 := by
    intro s hs z
    by_cases hz : d.weights (s, z) = 0
    · simp [hz]
    · rw [policyKernel_self θ hd' π hs, sum_prob_stay (hstay s hs z hz)]
      by_cases h1 : x'.1 = s <;> by_cases h2 : x'.2 = z <;> simp [h1, h2]
  have hA : ∀ z, d.weights (.A, z) = 0 := fun z => (hd z).1
  have hI : ∀ z, d.weights (.I, z) = 0 := fun z => (hd z).2.1
  have hU : ∀ z, d.weights (.U, z) = 0 := fun z => (hd z).2.2
  rw [Fintype.sum_prod_type, sum_infection]
  simp only [hA, hI, hU, zero_mul, sum_const_zero, add_zero, hrow .S (Or.inl rfl),
    hrow .R (Or.inr rfl)]
  obtain ⟨s', z'⟩ := x'
  cases s' <;> simp [hA, hI, hU]

include hα hc in
-- Item 2 of `stationary_equilibria`: for `α > 0` and `c_mig > 0`, with its hypotheses on `d` and
-- `π`.
private theorem diseaseFree_stationary {d : StdSimplex ℝ (State Z)}
    (hd : ∀ z, d.weights (.A, z) = 0 ∧ d.weights (.I, z) = 0 ∧ d.weights (.U, z) = 0)
    (hdZ : ∀ s z, z ∈ leaveZones θ s → d.weights (s, z) = 0) {π : Policy Z aMax}
    (hS : FollowsRule θ π .S) (hR : FollowsRule θ π .R) :
    (∀ x', d.weights x' = ∑ x, d.weights x * policyKernel (mdp θ π d) π x x') ∧
      (∀ z, π (.S, z) ∈ bestResponse θ π d (.S, z) ∧ π (.R, z) ∈ bestResponse θ π d (.R, z)) ∧
      (∀ (π' : Policy Z aMax) x, ∀ σ ∈ bestResponse θ π' d x, ∀ y, σ.weights y ≠ 0 →
        y.1 ∈ optimalActivations θ x.1 x.2) ∧
      ∃ π' : Policy Z aMax, (∀ z, π' (.S, z) = π (.S, z) ∧ π' (.R, z) = π (.R, z)) ∧
        IsStationaryEquilibrium θ π' d := by
  have hd' : ∀ z, d.weights (.A, z) = 0 ∧ d.weights (.I, z) = 0 :=
    fun z => ⟨(hd z).1, (hd z).2.1⟩
  -- every policy that agrees with `π` on `S` and `R` keeps `d` stationary
  have hstat : ∀ π' : Policy Z aMax, (∀ z, π' (.S, z) = π (.S, z) ∧ π' (.R, z) = π (.R, z)) →
      ∀ x', d.weights x' = ∑ x, d.weights x * policyKernel (mdp θ π' d) π' x x' := by
    intro π' hπ'
    refine stationary_of_stay θ hd fun s hs z hz y hy => ?_
    have hrule : FollowsRule θ π s := by rcases hs with rfl | rfl <;> assumption
    have hy' : (π (s, z)).weights y ≠ 0 := by
      rcases hs with rfl | rfl
      · rwa [← (hπ' z).1]
      · rwa [← (hπ' z).2]
    exact (hrule z y hy').2.2 fun hzZ => hz (hdZ s z hzZ)
  refine ⟨hstat π fun z => ⟨rfl, rfl⟩, fun z => ⟨mem_bestResponse_self θ hα hc hd'
    (Or.inl rfl) hS z, mem_bestResponse_self θ hα hc hd' (Or.inr rfl) hR z⟩,
    fun π' x σ hσ y hy => mem_optimalActivations_of_mem_bestResponse θ hd' π' x hσ hy, ?_⟩
  obtain ⟨π', d', hT, hBR, hdd⟩ := exists_fixedPoint {x : State Z | x.1 = .S ∨ x.1 = .R} π
    (deviationReward θ) (fun _ _ x => d.weights x) (fun _ _ x => d.weights_nonneg x)
    (fun _ _ => d.total_of_fintype) (fun _ _ _ _ hπ hd => tendsto_deviationReward θ hπ hd)
    (fun _ _ _ _ _ _ _ => tendsto_const_nhds)
  have hd'd : d' = d := StdSimplex.ext (Finsupp.ext hdd)
  subst hd'd
  have hagree : ∀ z, π' (.S, z) = π (.S, z) ∧ π' (.R, z) = π (.R, z) :=
    fun z => ⟨hT _ (Or.inl rfl), hT _ (Or.inr rfl)⟩
  have hS' : FollowsRule θ π' .S := fun z y hy => hS z y (by rwa [← (hagree z).1])
  have hR' : FollowsRule θ π' .R := fun z y hy => hR z y (by rwa [← (hagree z).2])
  refine ⟨π', hagree, fun x => ?_, hstat π' hagree⟩
  by_cases hx : x.1 = .S ∨ x.1 = .R
  · obtain ⟨s, z⟩ := x
    rcases hx with hx | hx
    · simp only at hx
      subst hx
      exact mem_bestResponse_self θ hα hc hd' (Or.inl rfl) hS' z
    · simp only at hx
      subst hx
      exact mem_bestResponse_self θ hα hc hd' (Or.inr rfl) hR' z
  · exact (mem_bestResponse_iff_forall_le θ π' d' x (π' x)).2 (hBR x hx)

end DiseaseFree

/-! ### The main theorem -/

/-- **Existence and disease-free stationary equilibria in the SAIR activation–migration game.**
Let `θ` be parameters of the game (`Parameters`), with a finite nonempty type `Z` of zones.

1. A stationary equilibrium `(π, d)` (`IsStationaryEquilibrium`) exists, where `π` ranges over
   all policies (`π` need not satisfy `SharesUnawarePolicy`).
2. Let `α > 0` and `c_mig > 0`. Write `r_act[s, z, a] = o[a] - c[s, z, a]`,
   `r*_act[s, z] = max_a r_act[s, z, a]` with maximizers `A*_{s,z}`,
   `r̄_act[s] = max_z r*_act[s, z]` with maximizers `Z̄_s`, and `Z⁰_s` for the set of zones `z`
   with `r̄_act[s] - r*_act[s, z] > (1 - α) / α * c_mig`. Let `d` be a distribution over the agent
   states with `d[A, z] = d[I, z] = d[U, z] = 0` for every zone `z` and `d[s, z] = 0` whenever
   `z ∈ Z⁰_s`. Let `π` be a policy that, in each of the infection states `s = S` and `s = R` and
   every zone `z`, puts mass only on actions `(a, z̃)` with `a ∈ A*_{s,z}`, with `z̃ ∈ Z̄_s` if
   `z ∈ Z⁰_s`, and with `z̃ = z` if `z ∉ Z⁰_s` (`FollowsRule`). Nothing is assumed of `π` in the
   infection states `A`, `I` and `U`, nor of `δ^R_U`, `o` and `c` beyond the fields of
   `Parameters`. Then, with `P(π, d)` the matrix `policyKernel (mdp θ π d) π` and `B_{s,z}` the
   best responses (`bestResponse`):
   * `d = d P(π, d)`;
   * `π[· | S, z] ∈ B_{S,z}(π, d)` and `π[· | R, z] ∈ B_{R,z}(π, d)` for every zone `z`;
   * for every policy `π'` and every agent state `(s, z)`, every `σ ∈ B_{s,z}(π', d)` puts mass
     only on actions `(a, z̃)` with `a ∈ A*_{s,z}`;
   * some policy `π'` with `π'[· | S, z] = π[· | S, z]` and `π'[· | R, z] = π[· | R, z]` for
     every zone `z` makes `(π', d)` a stationary equilibrium.

Source: E. Elokda, S. Bolognani, A. R. Hota, "A Dynamic Population Model of Strategic Interaction
and Migration under Epidemic Risk", arXiv:2109.03182 (2021), Section III and the Appendix.
Item 1: Theorem 1, for which the source refers to Theorem 1 of E. Elokda, A. Censi, S. Bolognani,
"Dynamic population games", arXiv:2104.14662 (2021), proved there with Kakutani's fixed-point
theorem; the source's policies satisfy `π[· | S, z] = π[· | A, z] = π[· | U, z]` (Section II.B),
and item 1 allows all policies. Item 2: Proposition 1 and its proof (Appendix). Proposition 1
assumes `δ^R_U, α, c_mig > 0` and the rule of item 2 in all five infection states, and states that
such a social state is a stationary equilibrium, which includes the first two bullets; its proof
argues the best responses of the agents in `S` and `R` only. Here the first two bullets assume the
rule in `S` and `R` alone. The third bullet for `s = S` and `s = R`: the proof's remark that, at a
distribution supported on `S` and `R`, the sets `A*_{s,z}` define the dominant activation
strategies of their agents, and, for `s = R`, the remark after Proposition 1. Not stated in the
cited source: the third bullet for `A`, `I` and `U`, and the fourth bullet. -/
theorem stationary_equilibria [Nonempty Z] (θ : Parameters Z aMax) :
    (∃ (π : Policy Z aMax) (d : StdSimplex ℝ (State Z)), IsStationaryEquilibrium θ π d) ∧
      (0 < θ.α → 0 < θ.cMig → ∀ (π : Policy Z aMax) (d : StdSimplex ℝ (State Z)),
        (∀ z, d.weights (.A, z) = 0 ∧ d.weights (.I, z) = 0 ∧ d.weights (.U, z) = 0) →
        (∀ s z, z ∈ leaveZones θ s → d.weights (s, z) = 0) →
        FollowsRule θ π .S → FollowsRule θ π .R →
        (∀ x', d.weights x' = ∑ x, d.weights x * policyKernel (mdp θ π d) π x x') ∧
        (∀ z, π (.S, z) ∈ bestResponse θ π d (.S, z) ∧
          π (.R, z) ∈ bestResponse θ π d (.R, z)) ∧
        (∀ (π' : Policy Z aMax) x, ∀ σ ∈ bestResponse θ π' d x, ∀ y, σ.weights y ≠ 0 →
          y.1 ∈ optimalActivations θ x.1 x.2) ∧
        ∃ π' : Policy Z aMax, (∀ z, π' (.S, z) = π (.S, z) ∧ π' (.R, z) = π (.R, z)) ∧
          IsStationaryEquilibrium θ π' d) :=
  ⟨exists_isStationaryEquilibrium θ, fun hα hc _ _ hd hdZ hS hR =>
    diseaseFree_stationary θ hα hc hd hdZ hS hR⟩

end Game

end Domains.Biology.Epidemiology.SAIRActivationMigration

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.StochasticCRNAbsorption
public import Domains.Biology.Dynamics.StochasticCRNErgodicity
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Analysis.PSeries
import MathlibExt.Probability.Distributions.ZeroTruncatedPoisson

/-!
# Stationary distributions of stochastic May–Leonard models

Barendregt and Thomas (2023) add demographic noise to May and Leonard's three-species cyclic
competition through a stochastic mass-action reaction network on `ℕ³` with system size `Ω`: for
each species `i`, with indices mod 3, birth `A_i → 2 A_i` at rate `b`, homocidal competition
`2 A_i → A_i`, and heterocidal competition `A_i + A_{i+1} → A_{i+1}` at rate `α / Ω` and
`A_i + A_{i+2} → A_{i+2}` at rate `β / Ω`. The **general variance model** adds individual death
`A_i → ∅` at rate `d` with `b - d = r`; the **minimal model** has no individual death and `b = r`.
Both have the mean-field equations `dN_i/dt = N_i (r - N_i/Ω - α N_{i+1}/Ω - β N_{i+2}/Ω)`.

For `Ω > 0`, `r > 0` and `α, β ≥ 0`, this file proves their Propositions 1 and 2:

* with individual death, `d > 0`, the point mass at `(0, 0, 0)` is the unique stationary
  distribution, and the chain goes extinct almost surely from every initial state;
* in the minimal model with `α + β > 0`, the stationary distributions are exactly the convex
  combinations of the point mass at `(0, 0, 0)` and three single-species laws, zero-truncated
  Poisson laws with parameter `r Ω`, and these four are its extremal stationary distributions.

## Main definitions

* `Reaction`, `network`: the five reactions of each species, as a
  `ComplexBalanced.ReactionNetwork` on the species `Fin 3`.
* `rateConstants b d α β Ω`: their rate constants. The general variance model is
  `rateConstants (r + d) d α β Ω` and the minimal model `rateConstants r 0 α β Ω`.
* `stationaryLaws κ`: the probability laws on `ℕ³` that solve the stationary chemical master
  equation `StochasticCRNErgodicity.IsStationaryMasterSolution` of the network, which is the
  master equation of its stochastic mass-action chain when `κ ≥ 0`.
* `extinctionLaw`, `survivorWeight r Ω i`: the point mass at `(0, 0, 0)` and the single-species
  weights `(r Ω)^{N_i} / (N_i! (e^{r Ω} - 1)) δ(N_{i+1}) δ(N_{i+2})`, `N_i ≥ 1`, of species `i`.
* `deathRate d α β Ω x i`: `x_i (d + (x_i - 1 + α x_{i+1} + β x_{i+2}) / Ω)`, which with
  `rateConstants b d α β Ω` is the total propensity, at the state `x`, of the four reactions that
  remove an individual of species `i`.
* `meanField r α β Ω`: the right-hand side of the mean-field equations.

## Main results

* `extinction_and_persistence`: for `Ω > 0`, `r > 0` and `α, β ≥ 0`, the mean-field equations of
  both models; Proposition 1 for `d > 0` (unique stationary law and almost sure extinction); and
  Proposition 2 for `α + β > 0` (the stationary laws of the minimal model are the mixtures of four
  distinct extremal laws, three of them zero-truncated Poisson).

## Implementation notes

* The source's species `1, 2, 3` are `0, 1, 2 : Fin 3`, where indices add cyclically.
* Propensities are those of `SystemsBiology.propensity`, `κ_r ∏_s x_s (x_s - 1) ⋯`. The source
  gives the homocidal reaction the rate constant `2 / Ω` in the convention `c N_i (N_i - 1) / 2`
  of its Appendix A, Eq. (A5), so `rateConstants` uses `(2 / Ω) / 2`: both give the propensity
  `N_i (N_i - 1) / Ω`, the one that the zero-truncated Poisson law balances.
* The minimal model keeps the death reactions with rate constant `0`. Their propensities vanish,
  so its master equation is that of the network without them.
* A stationary distribution is a probability solution of the stationary master equation, the
  stationarity of the source's Appendices B and C (`dp/dt = 0` in its master equation (B1)).
* Extinction is stated for the path of the stochastic mass-action chain built by the jump–hold
  construction (`StochasticCRNRegeneration.massAction`, `StochasticCRN.path`), the chain that the
  source simulates with Gillespie's algorithm.
* The mean-field equations of a mass-action network are its deterministic mass-action system
  (`ComplexBalanced.ReactionNetwork.massActionField`), the limit in Kurtz's law of large numbers
  (`StochasticCRNLLN.tendsto_measure_deviation_massAction`). With these rate constants they are
  the source's Eqs. (3) and (4) in the extensive variables `N_i`.
* Proposition 2 needs a competition: for `α = β = 0` the three species evolve independently, and
  products of single-species stationary laws, which charge two-species states, are stationary
  too. The heteroclinic cycling of the mean-field equations for `α + β > 2` with `α < 1` or
  `β < 1` (May and Leonard 1975) is not treated here.

## Proof outline

* *Proposition 1.* At a state with no outflow, the master equation forces the law to vanish at
  every state one death above it; starting from the empty state, every nonempty state carries no
  mass. Extinction follows from `StochasticCRNAbsorption.hitProb_eq_one_of_drift` with the total
  population as level: some death lowers it, and since homocidal competition is quadratic its
  drift `∑_i (b N_i - D_i(N))` is negative for large populations.
* *Proposition 2.* On the axis of species `i` the master equation is a birth–death balance with
  injections from the two-species states `n e_i + e_{i+1}` and `n e_i + e_{i+2}`. A positive
  injection would keep the net upward flux positive, so the axis weights would not decay faster
  than `1 / n`, which is not summable (`injection_eq_zero`). So the injections vanish, the states
  `e_i + e_{i+1}` carry no mass (here `α + β > 0` enters), and neither does any state with two or
  three species (`eq_zero_of_isMixed`), by induction along the homocidal and heterocidal deaths.
  On each axis detailed balance then gives the zero-truncated Poisson law.

## References

* N. W. Barendregt, P. J. Thomas, *Heteroclinic cycling and extinction in May–Leonard models
  with demographic stochasticity*, J. Math. Biol. 86 (2023), 30,
  <https://doi.org/10.1007/s00285-022-01859-4>, Eqs. (3)–(15), Propositions 1–2 and
  Appendices A–C.
* R. M. May, W. J. Leonard, *Nonlinear aspects of competition between three species*, SIAM J.
  Appl. Math. 29 (1975), 243–253.
-/

@[expose] public section

open Finset Real

namespace Domains.Biology.Dynamics.StochasticMayLeonard

open MathlibExt.Biology.Dynamics.ComplexBalanced MathlibExt.Biology.Dynamics.SystemsBiology
  MathlibExt.Biology.Dynamics.StochasticCRNErgodicity
  MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion
  MathlibExt.Biology.Dynamics.StochasticCRNRegeneration
  Domains.Biology.Dynamics.StochasticCRNAbsorption

/-- **Reactions of the stochastic May–Leonard networks.** The index type of the reactions of
`network`: for each species `i : Fin 3`, the five reactions `birth i`, `death i`, `homocidal i`,
`killedByNext i` and `killedBySecond i`, which `network` makes birth `A_i → 2 A_i`, individual
death `A_i → ∅`, homocidal competition `2 A_i → A_i`, and heterocidal competition
`A_i + A_{i+1} → A_{i+1}` and `A_i + A_{i+2} → A_{i+2}` (indices mod 3).

Source: N. W. Barendregt, P. J. Thomas, J. Math. Biol. 86 (2023), 30, Eqs. (6)–(10). -/
inductive Reaction : Type
  /-- The birth `A_i → 2 A_i` of species `i`. -/
  | birth (i : Fin 3)
  /-- The individual death `A_i → ∅` of species `i`. -/
  | death (i : Fin 3)
  /-- The homocidal competition `2 A_i → A_i` of species `i`. -/
  | homocidal (i : Fin 3)
  /-- The heterocidal competition `A_i + A_{i+1} → A_{i+1}`: species `i + 1` kills species `i`. -/
  | killedByNext (i : Fin 3)
  /-- The heterocidal competition `A_i + A_{i+2} → A_{i+2}`: species `i + 2` kills species `i`. -/
  | killedBySecond (i : Fin 3)

-- `Reaction` as five copies of `Fin 3`.
instance : Fintype Reaction :=
  Fintype.ofEquiv (Fin 3 ⊕ Fin 3 ⊕ Fin 3 ⊕ Fin 3 ⊕ Fin 3)
    { toFun := fun
        | .inl i => .birth i
        | .inr (.inl i) => .death i
        | .inr (.inr (.inl i)) => .homocidal i
        | .inr (.inr (.inr (.inl i))) => .killedByNext i
        | .inr (.inr (.inr (.inr i))) => .killedBySecond i
      invFun := fun
        | .birth i => .inl i
        | .death i => .inr (.inl i)
        | .homocidal i => .inr (.inr (.inl i))
        | .killedByNext i => .inr (.inr (.inr (.inl i)))
        | .killedBySecond i => .inr (.inr (.inr (.inr i)))
      left_inv := fun s => by rcases s with i | i | i | i | i <;> rfl
      right_inv := fun r => by cases r <;> rfl }

theorem sum_reaction {M : Type*} [AddCommMonoid M] (f : Reaction → M) :
    ∑ r, f r = ∑ i, (f (.birth i) + f (.death i) + f (.homocidal i) + f (.killedByNext i) +
      f (.killedBySecond i)) := by
  refine (Finset.sum_map _ _ _).trans ?_
  simp only [Fintype.sum_sum_type, Finset.sum_add_distrib, add_assoc]
  rfl

/-- **The stochastic May–Leonard reaction network.** Three species `A_0, A_1, A_2` (the source's
`A_1, A_2, A_3`) with, for each species `i` and indices mod 3, birth `A_i → 2 A_i`, individual
death `A_i → ∅`, homocidal competition `2 A_i → A_i`, and heterocidal competition
`A_i + A_{i+1} → A_{i+1}` and `A_i + A_{i+2} → A_{i+2}`, each reaction given by its source and
product complexes.

Source: N. W. Barendregt, P. J. Thomas, J. Math. Biol. 86 (2023), 30, Eqs. (6)–(10)
and (11)–(14). -/
def network : ReactionNetwork (Fin 3) Reaction where
  src
    | .birth i => Pi.single i 1
    | .death i => Pi.single i 1
    | .homocidal i => Pi.single i 2
    | .killedByNext i => Pi.single i 1 + Pi.single (i + 1) 1
    | .killedBySecond i => Pi.single i 1 + Pi.single (i + 2) 1
  prod
    | .birth i => Pi.single i 2
    | .death _ => 0
    | .homocidal i => Pi.single i 1
    | .killedByNext i => Pi.single (i + 1) 1
    | .killedBySecond i => Pi.single (i + 2) 1

/-- **Rate constants of the stochastic May–Leonard networks.** For a birth rate `b`, a death rate
`d`, competition coefficients `α`, `β` and a system size `Ω`: `b` for each birth, `d` for each
individual death, `(2 / Ω) / 2` for each homocidal competition, and `α / Ω` and `β / Ω` for the
heterocidal competitions with species `i + 1` and `i + 2`. They are rate constants for the
falling-factorial propensity `κ_r ∏_s x_s (x_s - 1) ⋯ (x_s - src_s + 1)` of
`SystemsBiology.propensity`; the source gives the homocidal reaction the rate constant `2 / Ω`
for the propensity `c N_i (N_i - 1) / 2`, and both conventions give `N_i (N_i - 1) / Ω`. The
general variance model is `rateConstants (r + d) d α β Ω`, and the minimal model, with no
individual death and `b = r`, is `rateConstants r 0 α β Ω`. Lean's `x / 0 = 0` applies when
`Ω = 0`.

Source: N. W. Barendregt, P. J. Thomas, J. Math. Biol. 86 (2023), 30, Eqs. (6)–(14) and
Appendix A, Eq. (A5). -/
noncomputable def rateConstants (b d α β Ω : ℝ) : Reaction → ℝ
  | .birth _ => b
  | .death _ => d
  | .homocidal _ => 2 / Ω / 2
  | .killedByNext _ => α / Ω
  | .killedBySecond _ => β / Ω

private theorem prod_descFactorial_single (x : Fin 3 → ℕ) (i : Fin 3) (k : ℕ) :
    ∏ s, ((x s).descFactorial ((Pi.single i k : Fin 3 → ℕ) s) : ℝ) = (x i).descFactorial k := by
  rw [Finset.prod_eq_single i (fun s _ hs => by simp [hs])
    (fun h => absurd (Finset.mem_univ i) h)]
  simp

private theorem prod_descFactorial_pair (x : Fin 3 → ℕ) (i j : Fin 3) (hij : i ≠ j) :
    ∏ s, ((x s).descFactorial ((Pi.single i 1 + Pi.single j 1 : Fin 3 → ℕ) s) : ℝ) =
      x i * x j := by
  fin_cases i <;> fin_cases j <;> simp_all [Fin.prod_univ_three, Pi.single_apply] <;> ring

private theorem add_one_ne (i : Fin 3) : i + 1 ≠ i := by fin_cases i <;> decide

private theorem add_two_ne (i : Fin 3) : i + 2 ≠ i := by fin_cases i <;> decide

private theorem add_two_ne_add_one (i : Fin 3) : i + 2 ≠ i + 1 := by fin_cases i <;> decide

private theorem single_le_iff (x : Fin 3 → ℕ) (i : Fin 3) (k : ℕ) :
    (Pi.single i k : Fin 3 → ℕ) ≤ x ↔ k ≤ x i := by
  constructor
  · intro h
    simpa using h i
  · intro h s
    by_cases hs : s = i
    · subst hs; simpa using h
    · simp [hs]

section Propensity

variable (κ : Reaction → ℝ) (x : Fin 3 → ℕ) (i : Fin 3)

theorem propensity_birth : propensity network κ (.birth i) x = κ (.birth i) * x i := by
  change κ (.birth i) * ∏ s, ((x s).descFactorial ((Pi.single i 1 : Fin 3 → ℕ) s) : ℝ) = _
  rw [prod_descFactorial_single, Nat.descFactorial_one]

theorem propensity_death : propensity network κ (.death i) x = κ (.death i) * x i := by
  change κ (.death i) * ∏ s, ((x s).descFactorial ((Pi.single i 1 : Fin 3 → ℕ) s) : ℝ) = _
  rw [prod_descFactorial_single, Nat.descFactorial_one]

theorem propensity_homocidal :
    propensity network κ (.homocidal i) x = κ (.homocidal i) * (x i * ((x i : ℝ) - 1)) := by
  change κ (.homocidal i) * ∏ s, ((x s).descFactorial ((Pi.single i 2 : Fin 3 → ℕ) s) : ℝ) = _
  rw [prod_descFactorial_single, Nat.cast_descFactorial_two]

theorem propensity_killedByNext :
    propensity network κ (.killedByNext i) x = κ (.killedByNext i) * (x i * x (i + 1)) := by
  change κ (.killedByNext i) * ∏ s, ((x s).descFactorial
    ((Pi.single i 1 + Pi.single (i + 1) 1 : Fin 3 → ℕ) s) : ℝ) = _
  rw [prod_descFactorial_pair x i (i + 1) (add_one_ne i).symm]

theorem propensity_killedBySecond :
    propensity network κ (.killedBySecond i) x = κ (.killedBySecond i) * (x i * x (i + 2)) := by
  change κ (.killedBySecond i) * ∏ s, ((x s).descFactorial
    ((Pi.single i 1 + Pi.single (i + 2) 1 : Fin 3 → ℕ) s) : ℝ) = _
  rw [prod_descFactorial_pair x i (i + 2) (add_two_ne i).symm]

end Propensity

section Inflow

variable (κ : Reaction → ℝ) (p : (Fin 3 → ℕ) → ℝ) (x : Fin 3 → ℕ) (i : Fin 3)

private theorem add_single_apply_self : (x + Pi.single i 1 : Fin 3 → ℕ) i = x i + 1 := by simp

private theorem add_single_apply_add_one : (x + Pi.single i 1 : Fin 3 → ℕ) (i + 1) = x (i + 1) := by
  simp [add_one_ne i]

private theorem add_single_apply_add_two : (x + Pi.single i 1 : Fin 3 → ℕ) (i + 2) = x (i + 2) := by
  simp [add_two_ne i]

private theorem inflow_birth :
    (if network.prod (.birth i) ≤ x then
      p (unfire network (.birth i) x) * propensity network κ (.birth i)
        (unfire network (.birth i) x) else 0) =
      p (x - Pi.single i 1) * (κ (.birth i) * ((x i - 1 : ℕ) : ℝ)) := by
  by_cases h : 2 ≤ x i
  · have hle : network.prod (.birth i) ≤ x := (single_le_iff x i 2).2 h
    have hu : unfire network (.birth i) x = x - Pi.single i 1 := by
      funext s
      simp only [unfire, ReactionNetwork.unfire, network, Pi.sub_apply]
      by_cases hs : s = i
      · subst hs; simp; omega
      · simp [hs]
    rw [ite_eq_left hle, hu, propensity_birth]
    simp
  · have hle : ¬ network.prod (.birth i) ≤ x := fun h' => h ((single_le_iff x i 2).1 h')
    rw [ite_eq_right hle, show x i - 1 = 0 by omega]
    simp

private theorem inflow_death :
    (if network.prod (.death i) ≤ x then
      p (unfire network (.death i) x) * propensity network κ (.death i)
        (unfire network (.death i) x) else 0) =
      p (x + Pi.single i 1) * (κ (.death i) * ((x i : ℝ) + 1)) := by
  have hle : network.prod (.death i) ≤ x := fun s => by simp [network]
  have hu : unfire network (.death i) x = x + Pi.single i 1 := by
    funext s
    simp [unfire, ReactionNetwork.unfire, network]
  rw [ite_eq_left hle, hu, propensity_death, add_single_apply_self]
  push_cast
  ring

private theorem inflow_homocidal :
    (if network.prod (.homocidal i) ≤ x then
      p (unfire network (.homocidal i) x) * propensity network κ (.homocidal i)
        (unfire network (.homocidal i) x) else 0) =
      p (x + Pi.single i 1) * (κ (.homocidal i) * (((x i : ℝ) + 1) * x i)) := by
  by_cases h : 1 ≤ x i
  · have hle : network.prod (.homocidal i) ≤ x := (single_le_iff x i 1).2 h
    have hu : unfire network (.homocidal i) x = x + Pi.single i 1 := by
      funext s
      simp only [unfire, ReactionNetwork.unfire, network, Pi.add_apply]
      by_cases hs : s = i
      · subst hs; simp; omega
      · simp [hs]
    rw [ite_eq_left hle, hu, propensity_homocidal, add_single_apply_self]
    push_cast
    ring
  · have hle : ¬ network.prod (.homocidal i) ≤ x := fun h' => h ((single_le_iff x i 1).1 h')
    rw [ite_eq_right hle, show x i = 0 by omega]
    simp

private theorem inflow_killedByNext :
    (if network.prod (.killedByNext i) ≤ x then
      p (unfire network (.killedByNext i) x) * propensity network κ (.killedByNext i)
        (unfire network (.killedByNext i) x) else 0) =
      p (x + Pi.single i 1) * (κ (.killedByNext i) * (((x i : ℝ) + 1) * x (i + 1))) := by
  by_cases h : 1 ≤ x (i + 1)
  · have hle : network.prod (.killedByNext i) ≤ x := (single_le_iff x (i + 1) 1).2 h
    have hu : unfire network (.killedByNext i) x = x + Pi.single i 1 := by
      funext s
      simp only [unfire, ReactionNetwork.unfire, network, Pi.add_apply]
      by_cases hs : s = i
      · subst hs; simp
      · by_cases hs' : s = i + 1
        · subst hs'; simp [hs]; omega
        · simp [hs, hs']
    rw [ite_eq_left hle, hu, propensity_killedByNext, add_single_apply_self,
      add_single_apply_add_one]
    push_cast
    ring
  · have hle : ¬ network.prod (.killedByNext i) ≤ x := fun h' =>
      h ((single_le_iff x (i + 1) 1).1 h')
    rw [ite_eq_right hle, show x (i + 1) = 0 by omega]
    simp

private theorem inflow_killedBySecond :
    (if network.prod (.killedBySecond i) ≤ x then
      p (unfire network (.killedBySecond i) x) * propensity network κ (.killedBySecond i)
        (unfire network (.killedBySecond i) x) else 0) =
      p (x + Pi.single i 1) * (κ (.killedBySecond i) * (((x i : ℝ) + 1) * x (i + 2))) := by
  by_cases h : 1 ≤ x (i + 2)
  · have hle : network.prod (.killedBySecond i) ≤ x := (single_le_iff x (i + 2) 1).2 h
    have hu : unfire network (.killedBySecond i) x = x + Pi.single i 1 := by
      funext s
      simp only [unfire, ReactionNetwork.unfire, network, Pi.add_apply]
      by_cases hs : s = i
      · subst hs; simp
      · by_cases hs' : s = i + 2
        · subst hs'; simp [hs]; omega
        · simp [hs, hs']
    rw [ite_eq_left hle, hu, propensity_killedBySecond, add_single_apply_self,
      add_single_apply_add_two]
    push_cast
    ring
  · have hle : ¬ network.prod (.killedBySecond i) ≤ x := fun h' =>
      h ((single_le_iff x (i + 2) 1).1 h')
    rw [ite_eq_right hle, show x (i + 2) = 0 by omega]
    simp

end Inflow

/-- **Death rate of species `i` in the stochastic May–Leonard models.** For a death rate `d`,
competition coefficients `α`, `β`, a system size `Ω`, a state `x ∈ ℕ³` and a species `i`, the
number `x_i (d + (x_i - 1 + α x_{i+1} + β x_{i+2}) / Ω)`. Lean's `x / 0 = 0` applies when
`Ω = 0`.

Source: N. W. Barendregt, P. J. Thomas, J. Math. Biol. 86 (2023), 30, Appendix B, Eq. (B1), where
it is the rate at which species `i` loses individuals at the state `x`. -/
noncomputable def deathRate (d α β Ω : ℝ) (x : Fin 3 → ℕ) (i : Fin 3) : ℝ :=
  x i * (d + ((x i : ℝ) - 1 + α * x (i + 1) + β * x (i + 2)) / Ω)

theorem sum_propensity (b d α β Ω : ℝ) (x : Fin 3 → ℕ) :
    ∑ r, propensity network (rateConstants b d α β Ω) r x =
      ∑ i, (b * x i + deathRate d α β Ω x i) := by
  rw [sum_reaction]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [propensity_birth, propensity_death, propensity_homocidal, propensity_killedByNext,
    propensity_killedBySecond]
  simp only [rateConstants, deathRate]
  ring

-- The stationary master equation of the May–Leonard network, written out: the outflow at `x`
-- against the inflow from `x - e_i` (births) and from `x + e_i` (deaths).
theorem isStationaryMasterSolution_iff (b d α β Ω : ℝ) (p : (Fin 3 → ℕ) → ℝ) :
    IsStationaryMasterSolution network (rateConstants b d α β Ω) p ↔
      ∀ x, p x * ∑ i, (b * x i + deathRate d α β Ω x i) =
        ∑ i, (p (x - Pi.single i 1) * (b * ((x i - 1 : ℕ) : ℝ)) +
          p (x + Pi.single i 1) * deathRate d α β Ω (x + Pi.single i 1) i) := by
  refine forall_congr' fun x => ?_
  rw [sum_propensity, Finset.sum_filter, sum_reaction]
  have key : ∀ i, (p (x - Pi.single i 1) * (b * ((x i - 1 : ℕ) : ℝ)) +
      p (x + Pi.single i 1) * deathRate d α β Ω (x + Pi.single i 1) i) =
      (if network.prod (.birth i) ≤ x then
        p (unfire network (.birth i) x) * propensity network (rateConstants b d α β Ω) (.birth i)
          (unfire network (.birth i) x) else 0) +
      (if network.prod (.death i) ≤ x then
        p (unfire network (.death i) x) * propensity network (rateConstants b d α β Ω) (.death i)
          (unfire network (.death i) x) else 0) +
      (if network.prod (.homocidal i) ≤ x then
        p (unfire network (.homocidal i) x) *
          propensity network (rateConstants b d α β Ω) (.homocidal i)
          (unfire network (.homocidal i) x) else 0) +
      (if network.prod (.killedByNext i) ≤ x then
        p (unfire network (.killedByNext i) x) *
          propensity network (rateConstants b d α β Ω) (.killedByNext i)
          (unfire network (.killedByNext i) x) else 0) +
      (if network.prod (.killedBySecond i) ≤ x then
        p (unfire network (.killedBySecond i) x) *
          propensity network (rateConstants b d α β Ω) (.killedBySecond i)
          (unfire network (.killedBySecond i) x) else 0) := fun i => by
    rw [inflow_birth, inflow_death, inflow_homocidal, inflow_killedByNext,
      inflow_killedBySecond]
    simp only [rateConstants, deathRate, add_single_apply_self, add_single_apply_add_one,
      add_single_apply_add_two]
    push_cast
    ring
  rw [Finset.sum_congr rfl fun i _ => key i]

theorem deathRate_nonneg {d α β Ω : ℝ} (hd : 0 ≤ d) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hΩ : 0 < Ω)
    (x : Fin 3 → ℕ) (i : Fin 3) : 0 ≤ deathRate d α β Ω x i := by
  unfold deathRate
  rcases Nat.eq_zero_or_pos (x i) with h | h
  · simp [h]
  · have h1 : (1 : ℝ) ≤ x i := by exact_mod_cast h
    have : 0 ≤ ((x i : ℝ) - 1 + α * x (i + 1) + β * x (i + 2)) / Ω := by positivity
    positivity

theorem deathRate_add_single (d α β Ω : ℝ) (x : Fin 3 → ℕ) (i : Fin 3) :
    deathRate d α β Ω (x + Pi.single i 1) i =
      ((x i : ℝ) + 1) * (d + ((x i : ℝ) + α * x (i + 1) + β * x (i + 2)) / Ω) := by
  simp only [deathRate, add_single_apply_self, add_single_apply_add_one, add_single_apply_add_two]
  push_cast
  ring

private theorem total_add_single (x : Fin 3 → ℕ) (j : Fin 3) :
    ∑ s, (x + Pi.single j 1 : Fin 3 → ℕ) s = ∑ s, x s + 1 := by
  simp [Finset.sum_add_distrib]

private theorem sub_single_add_single {x : Fin 3 → ℕ} {j : Fin 3} (h : 1 ≤ x j) :
    x - Pi.single j 1 + Pi.single j 1 = x := by
  funext s
  by_cases hs : s = j
  · subst hs; simp; omega
  · simp [hs]

private theorem exists_pos_of_ne_zero {x : Fin 3 → ℕ} (hx : x ≠ 0) : ∃ j, 1 ≤ x j := by
  by_contra h
  push Not at h
  exact hx (funext fun s => by have := h s; rw [Pi.zero_apply]; omega)

/-- **Probability solutions of the stationary master equation of a May–Leonard network.** For rate
constants `κ`, the functions `π : ℕ³ → ℝ` that are nonnegative, sum to `1` (`HasSum π 1`) and
solve the stationary chemical master equation of `network` with the mass-action propensities
`λ_r(x) = κ_r ∏_s x_s (x_s - 1) ⋯ (x_s - src_s + 1)`
(`StochasticCRNErgodicity.IsStationaryMasterSolution`): at every state `x`,
`π(x) ∑_r λ_r(x) = ∑_r π(w_r) λ_r(w_r)`, the second sum over the reactions `r` whose product
complex fits into `x`, with `w_r = x - prod r + src r` the state that `r` moves to `x`. The
equation is defined for all real `κ`; it is the master equation of the network's stochastic
mass-action chain when `κ ≥ 0`.

Source: N. W. Barendregt, P. J. Thomas, J. Math. Biol. 86 (2023), 30, Appendix B, Eq. (B1),
where a stationary distribution solves `dp/dt = 0`. -/
def stationaryLaws (κ : Reaction → ℝ) : Set ((Fin 3 → ℕ) → ℝ) :=
  {p | (∀ x, 0 ≤ p x) ∧ HasSum p 1 ∧ IsStationaryMasterSolution network κ p}

/-- **Extinction law of the stochastic May–Leonard models.** The point mass `δ_{(0,0,0)}`, which is
`1` at the empty state and `0` at every other state.

Source: N. W. Barendregt, P. J. Thomas, J. Math. Biol. 86 (2023), 30, Propositions 1–2. -/
noncomputable def extinctionLaw : (Fin 3 → ℕ) → ℝ := fun x => if x = 0 then 1 else 0

theorem extinctionLaw_mem_stationaryLaws (b d α β Ω : ℝ) :
    extinctionLaw ∈ stationaryLaws (rateConstants b d α β Ω) := by
  refine ⟨fun x => by unfold extinctionLaw; split_ifs <;> norm_num, ?_, ?_⟩
  · exact hasSum_ite_eq 0 1
  · rw [isStationaryMasterSolution_iff]
    intro x
    have hrhs : ∀ i, extinctionLaw (x - Pi.single i 1) * (b * ((x i - 1 : ℕ) : ℝ)) +
        extinctionLaw (x + Pi.single i 1) * deathRate d α β Ω (x + Pi.single i 1) i = 0 := by
      intro i
      have h1 : extinctionLaw (x + Pi.single i 1) = 0 := by
        unfold extinctionLaw
        rw [ite_eq_right]
        intro h
        have := congrFun h i
        simp at this
      have h2 : extinctionLaw (x - Pi.single i 1) * (b * ((x i - 1 : ℕ) : ℝ)) = 0 := by
        unfold extinctionLaw
        split_ifs with h
        · have hxi := congrFun h i
          simp only [Pi.sub_apply, Pi.single_eq_same, Pi.zero_apply] at hxi
          rw [show x i - 1 = 0 by omega]
          simp
        · simp
      rw [h1, h2]
      simp
    rw [Finset.sum_congr rfl fun i _ => hrhs i, Finset.sum_const_zero]
    unfold extinctionLaw
    split_ifs with h
    · subst h; simp [deathRate]
    · simp

-- For `b, d, α, β ≥ 0`, `Ω > 0` and a nonnegative solution `p` of the master equation: if the
-- outflow at `z` vanishes, so does the inflow from the death of species `j` at `z + e_j`.
theorem eq_zero_of_outflow_eq_zero {b d α β Ω : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hΩ : 0 < Ω) {p : (Fin 3 → ℕ) → ℝ} (hp0 : ∀ x, 0 ≤ p x)
    (hm : IsStationaryMasterSolution network (rateConstants b d α β Ω) p) {z : Fin 3 → ℕ}
    (hz : p z * ∑ i, (b * z i + deathRate d α β Ω z i) = 0) (j : Fin 3) :
    p (z + Pi.single j 1) * deathRate d α β Ω (z + Pi.single j 1) j = 0 := by
  rw [isStationaryMasterSolution_iff] at hm
  have h := (hm z).symm.trans hz
  have hnn : ∀ i ∈ (univ : Finset (Fin 3)), 0 ≤ p (z - Pi.single i 1) * (b * ((z i - 1 : ℕ) : ℝ)) +
      p (z + Pi.single i 1) * deathRate d α β Ω (z + Pi.single i 1) i := fun i _ =>
    add_nonneg (mul_nonneg (hp0 _) (mul_nonneg hb (Nat.cast_nonneg _)))
      (mul_nonneg (hp0 _) (deathRate_nonneg hd hα hβ hΩ _ _))
  have hj := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h j (Finset.mem_univ j)
  exact ((add_eq_zero_iff_of_nonneg (mul_nonneg (hp0 _) (mul_nonneg hb (Nat.cast_nonneg _)))
    (mul_nonneg (hp0 _) (deathRate_nonneg hd hα hβ hΩ _ _))).1 hj).2

private theorem outflow_zero (b d α β Ω : ℝ) :
    ∑ i, (b * (0 : Fin 3 → ℕ) i + deathRate d α β Ω 0 i) = 0 := by
  simp [deathRate]

-- Proposition 1: for `b, α, β ≥ 0`, `d, Ω > 0`, a stationary law vanishes off `(0, 0, 0)`.
theorem eq_zero_of_mem_stationaryLaws {b d α β Ω : ℝ} (hb : 0 ≤ b) (hd : 0 < d) (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hΩ : 0 < Ω) {p : (Fin 3 → ℕ) → ℝ}
    (hp : p ∈ stationaryLaws (rateConstants b d α β Ω)) {y : Fin 3 → ℕ} (hy : y ≠ 0) :
    p y = 0 := by
  obtain ⟨hp0, -, hm⟩ := hp
  obtain ⟨n, hn⟩ : ∃ n, ∑ s, y s = n := ⟨_, rfl⟩
  induction n generalizing y with
  | zero =>
    exact absurd (funext fun s => by
      have := (Finset.sum_eq_zero_iff.1 hn) s (Finset.mem_univ s); simpa using this) hy
  | succ n ih =>
    obtain ⟨j, hj⟩ := exists_pos_of_ne_zero hy
    set z := y - Pi.single j 1 with hzdef
    have hyz : z + Pi.single j 1 = y := sub_single_add_single hj
    have hzn : ∑ s, z s = n := by
      have := total_add_single z j
      rw [hyz, hn] at this
      omega
    have hout : p z * ∑ i, (b * z i + deathRate d α β Ω z i) = 0 := by
      by_cases hz : z = 0
      · rw [hz, outflow_zero, mul_zero]
      · rw [ih hz hzn, zero_mul]
    have h := eq_zero_of_outflow_eq_zero hb hd.le hα hβ hΩ hp0 hm hout j
    rw [hyz] at h
    have hD : deathRate d α β Ω y j ≠ 0 := by
      rw [← hyz, deathRate_add_single]
      have : 0 < (d + ((z j : ℝ) + α * z (j + 1) + β * z (j + 2)) / Ω) := by positivity
      positivity
    exact (mul_eq_zero.1 h).resolve_right hD

theorem stationaryLaws_eq_singleton {b d α β Ω : ℝ} (hb : 0 ≤ b) (hd : 0 < d) (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hΩ : 0 < Ω) : stationaryLaws (rateConstants b d α β Ω) = {extinctionLaw} := by
  ext p
  constructor
  · intro hp
    have hzero : ∀ y, y ≠ 0 → p y = 0 := fun y hy =>
      eq_zero_of_mem_stationaryLaws hb hd hα hβ hΩ hp hy
    have hsum := hp.2.1
    have hp_eq : p = fun x => if x = 0 then p 0 else 0 := funext fun x => by
      split_ifs with h
      · rw [h]
      · exact hzero x h
    have h1 : p 0 = 1 := by
      rw [hp_eq] at hsum
      exact (hasSum_ite_eq 0 (p 0)).unique hsum
    rw [Set.mem_singleton_iff, hp_eq, h1]
    rfl
  · rintro rfl
    exact extinctionLaw_mem_stationaryLaws b d α β Ω

/-! ### The minimal model -/

private theorem add_one_add_one (i : Fin 3) : i + 1 + 1 = i + 2 := by fin_cases i <;> rfl

private theorem add_one_add_two (i : Fin 3) : i + 1 + 2 = i := by fin_cases i <;> rfl

private theorem add_two_add_one (i : Fin 3) : i + 2 + 1 = i := by fin_cases i <;> rfl

private theorem add_two_add_two (i : Fin 3) : i + 2 + 2 = i + 1 := by fin_cases i <;> rfl

private theorem sum_rotate {M : Type*} [AddCommMonoid M] (f : Fin 3 → M) (i : Fin 3) :
    ∑ j, f j = f i + f (i + 1) + f (i + 2) := by
  fin_cases i <;> simp [Fin.sum_univ_three] <;> abel

/-- **Single-species weights of species `i` in the minimal May–Leonard model.** For real `r`, `Ω`
and a species `i`, the function on `ℕ³` that is `(r Ω)^{N_i} / (N_i! (e^{r Ω} - 1))` when
`N_i ≥ 1` and `N_{i+1} = N_{i+2} = 0`, and `0` at every other state:
`(r Ω)^{N_i} / (N_i! (e^{r Ω} - 1)) δ(N_{i+1}) δ(N_{i+2})` for `N_i ≥ 1`. Its denominator vanishes
only when `r Ω = 0`, where Lean's `x / 0 = 0` applies.

Source: N. W. Barendregt, P. J. Thomas, J. Math. Biol. 86 (2023), 30, Proposition 2,
Eq. (15). -/
noncomputable def survivorWeight (r Ω : ℝ) (i : Fin 3) : (Fin 3 → ℕ) → ℝ := fun x =>
  if 1 ≤ x i ∧ x (i + 1) = 0 ∧ x (i + 2) = 0 then
    (r * Ω) ^ x i / ((x i).factorial * (Real.exp (r * Ω) - 1)) else 0

theorem survivorWeight_single (r Ω : ℝ) (i : Fin 3) (n : ℕ) :
    survivorWeight r Ω i (Pi.single i n) =
      if 1 ≤ n then (r * Ω) ^ n / (n.factorial * (Real.exp (r * Ω) - 1)) else 0 := by
  simp [survivorWeight, add_one_ne i, add_two_ne i]

theorem survivorWeight_eq_zero {r Ω : ℝ} {i : Fin 3} {x : Fin 3 → ℕ}
    (h : 1 ≤ x (i + 1) ∨ 1 ≤ x (i + 2)) : survivorWeight r Ω i x = 0 := by
  unfold survivorWeight
  rw [ite_eq_right]
  intro h'
  omega

theorem survivorWeight_zero (r Ω : ℝ) (i : Fin 3) : survivorWeight r Ω i 0 = 0 := by
  simp [survivorWeight]

theorem survivorWeight_nonneg {r Ω : ℝ} (hc : 0 < r * Ω) (i : Fin 3) (x : Fin 3 → ℕ) :
    0 ≤ survivorWeight r Ω i x := by
  have hE : 0 < Real.exp (r * Ω) - 1 := by linarith [Real.add_one_lt_exp hc.ne']
  unfold survivorWeight
  split_ifs
  · positivity
  · exact le_rfl

private theorem eq_single_of {x : Fin 3 → ℕ} {i : Fin 3} (h1 : x (i + 1) = 0) (h2 : x (i + 2) = 0) :
    x = Pi.single i (x i) := by
  funext s
  by_cases hs : s = i
  · subst hs; simp
  · have : s = i + 1 ∨ s = i + 2 := by fin_cases i <;> fin_cases s <;> simp_all
    rcases this with rfl | rfl
    · simp [add_one_ne i, h1]
    · simp [add_two_ne i, h2]

theorem hasSum_survivorWeight {r Ω : ℝ} (hc : 0 < r * Ω) (i : Fin 3) :
    HasSum (survivorWeight r Ω i) 1 := by
  have hE : Real.exp (r * Ω) - 1 ≠ 0 := by linarith [Real.add_one_lt_exp hc.ne']
  have hinj : Function.Injective (fun n : ℕ => (Pi.single i n : Fin 3 → ℕ)) :=
    fun a b h => by simpa using congrFun h i
  rw [← hinj.hasSum_iff]
  · have hexp : HasSum (fun n : ℕ => (r * Ω) ^ n / n.factorial) (Real.exp (r * Ω)) := by
      rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (r * Ω)
    have h0 : HasSum (fun n : ℕ => if 1 ≤ n then (r * Ω) ^ n / n.factorial else 0)
        (Real.exp (r * Ω) - 1) := by
      have := hexp.update 0 0
      convert this using 1
      · funext n
        rcases n with _ | n
        · simp
        · simp [Function.update]
      · simp; ring
    have := h0.div_const (Real.exp (r * Ω) - 1)
    rw [div_self hE] at this
    refine this.congr_fun fun n => ?_
    simp only [Function.comp, survivorWeight_single]
    split_ifs
    · rw [div_div]
    · simp
  · intro x hx
    apply survivorWeight_eq_zero (i := i)
    by_contra h
    push Not at h
    exact hx ⟨x i, (eq_single_of (by omega) (by omega)).symm⟩

private theorem sub_single_apply_of_ne {x : Fin 3 → ℕ} {i j : Fin 3} (h : j ≠ i) :
    (x - Pi.single i 1 : Fin 3 → ℕ) j = x j := by
  simp [h]

private theorem add_single_apply_of_ne {x : Fin 3 → ℕ} {i j : Fin 3} (h : j ≠ i) :
    (x + Pi.single i 1 : Fin 3 → ℕ) j = x j := by
  simp [h]

private theorem single_sub_single (i : Fin 3) (n : ℕ) :
    (Pi.single i n - Pi.single i 1 : Fin 3 → ℕ) = Pi.single i (n - 1) := by
  funext s; by_cases hs : s = i
  · subst hs; simp
  · simp [hs]

private theorem single_add_single (i : Fin 3) (n : ℕ) :
    (Pi.single i n + Pi.single i 1 : Fin 3 → ℕ) = Pi.single i (n + 1) := by
  funext s; by_cases hs : s = i
  · subst hs; simp
  · simp [hs]

-- The stationary master equation of the minimal model at the state `n e_i`, with the inflow from
-- the two-species states `n e_i + e_{i+1}` and `n e_i + e_{i+2}` written out.
theorem master_single {r α β Ω : ℝ} {p : (Fin 3 → ℕ) → ℝ}
    (hm : IsStationaryMasterSolution network (rateConstants r 0 α β Ω) p) (i : Fin 3) (n : ℕ) :
    p (Pi.single i n) * (r * n + n * ((n : ℝ) - 1) / Ω) =
      p (Pi.single i (n - 1)) * (r * ((n - 1 : ℕ) : ℝ)) +
        p (Pi.single i (n + 1)) * (((n : ℝ) + 1) * n / Ω) +
        p (Pi.single i n + Pi.single (i + 1) 1) * (β * n / Ω) +
        p (Pi.single i n + Pi.single (i + 2) 1) * (α * n / Ω) := by
  rw [isStationaryMasterSolution_iff] at hm
  have h := hm (Pi.single i n)
  rw [sum_rotate _ i, sum_rotate _ i] at h
  have e1 : (Pi.single i n : Fin 3 → ℕ) (i + 1) = 0 := by simp [add_one_ne i]
  have e2 : (Pi.single i n : Fin 3 → ℕ) (i + 2) = 0 := by simp [add_two_ne i]
  have e0 : (Pi.single i n : Fin 3 → ℕ) i = n := by simp
  have d0 : deathRate 0 α β Ω (Pi.single i n) i = n * ((n : ℝ) - 1) / Ω := by
    simp only [deathRate, e0, e1, e2]; push_cast; ring
  have d1 : deathRate 0 α β Ω (Pi.single i n) (i + 1) = 0 := by simp [deathRate]
  have d2 : deathRate 0 α β Ω (Pi.single i n) (i + 2) = 0 := by simp [deathRate]
  have r0 : deathRate 0 α β Ω (Pi.single i n + Pi.single i 1) i = ((n : ℝ) + 1) * n / Ω := by
    rw [deathRate_add_single, e0, e1, e2]; push_cast; ring
  have r1 : deathRate 0 α β Ω (Pi.single i n + Pi.single (i + 1) 1) (i + 1) = β * n / Ω := by
    rw [deathRate_add_single, e1, add_one_add_one, e2, add_one_add_two, e0]; push_cast; ring
  have r2 : deathRate 0 α β Ω (Pi.single i n + Pi.single (i + 2) 1) (i + 2) = α * n / Ω := by
    rw [deathRate_add_single, e2, add_two_add_one, e0, add_two_add_two, e1]; push_cast; ring
  rw [e0, e1, e2, d0, d1, d2, r0, r1, r2, single_sub_single, single_add_single] at h
  simp only [Nat.zero_sub, Nat.cast_zero, mul_zero, add_zero, zero_add] at h
  linarith

-- For `Ω > 0`, the weights of species `i` solve the master equation of the minimal model:
-- on the axis of `i` by detailed balance `r n π(n) = (n + 1) n π(n + 1) / Ω`; off it both sides
-- vanish.
theorem isStationaryMasterSolution_survivorWeight {r α β Ω : ℝ} (hΩ : 0 < Ω) (i : Fin 3) :
    IsStationaryMasterSolution network (rateConstants r 0 α β Ω) (survivorWeight r Ω i) := by
  rw [isStationaryMasterSolution_iff]
  intro x
  by_cases hoff : 1 ≤ x (i + 1) ∨ 1 ≤ x (i + 2)
  · -- off the axis: every term vanishes
    rw [survivorWeight_eq_zero hoff, zero_mul]
    symm
    refine Finset.sum_eq_zero fun j _ => ?_
    have h1 : survivorWeight r Ω i (x + Pi.single j 1) = 0 := by
      apply survivorWeight_eq_zero
      rcases hoff with h | h
      · left; simp only [Pi.add_apply]; omega
      · right; simp only [Pi.add_apply]; omega
    have h2 : survivorWeight r Ω i (x - Pi.single j 1) * (r * ((x j - 1 : ℕ) : ℝ)) = 0 := by
      by_cases hj : x j - 1 = 0
      · rw [hj]; simp
      · rw [survivorWeight_eq_zero, zero_mul]
        rcases hoff with h | h
        · left
          by_cases hji : j = i + 1
          · subst hji; simp; omega
          · rw [sub_single_apply_of_ne (Ne.symm hji)]; exact h
        · right
          by_cases hji : j = i + 2
          · subst hji; simp; omega
          · rw [sub_single_apply_of_ne (Ne.symm hji)]; exact h
    rw [h1, h2]
    simp
  · -- on the axis: `x = n e_i`
    push Not at hoff
    obtain ⟨n, hn⟩ : ∃ n, x i = n := ⟨_, rfl⟩
    have hx : x = Pi.single i n := hn ▸ eq_single_of (by omega) (by omega)
    subst hx
    rw [sum_rotate _ i, sum_rotate _ i]
    have e1 : ∀ m : ℕ, (Pi.single i m : Fin 3 → ℕ) (i + 1) = 0 := fun m => by
      simp [add_one_ne i]
    have e2 : ∀ m : ℕ, (Pi.single i m : Fin 3 → ℕ) (i + 2) = 0 := fun m => by
      simp [add_two_ne i]
    have e0 : ∀ m : ℕ, (Pi.single i m : Fin 3 → ℕ) i = m := fun m => by simp
    have q1 : survivorWeight r Ω i (Pi.single i n + Pi.single (i + 1) 1) = 0 :=
      survivorWeight_eq_zero (Or.inl (by simp [add_one_ne i]))
    have q2 : survivorWeight r Ω i (Pi.single i n + Pi.single (i + 2) 1) = 0 :=
      survivorWeight_eq_zero (Or.inr (by simp [add_two_ne i]))
    rw [e0, e1, e2, q1, q2, single_sub_single, single_add_single, survivorWeight_single,
      survivorWeight_single, survivorWeight_single]
    simp only [deathRate, e0, e1, e2, Nat.zero_sub, Nat.cast_zero, mul_zero, zero_mul,
      add_zero, zero_add]
    rcases Nat.lt_or_ge n 1 with h0 | h1
    · obtain rfl : n = 0 := by omega
      simp
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp only [Nat.add_sub_cancel, show 1 ≤ m + 1 from by omega,
        show 1 ≤ m + 1 + 1 from by omega, ite_true]
      rcases Nat.eq_zero_or_pos m with hm | hm
      · subst hm
        simp only [show ¬ (1 ≤ 0) from by omega, ite_false, zero_mul, zero_add]
        simp only [Nat.factorial, Nat.cast_one]
        push_cast
        field_simp
        ring
      · simp only [show 1 ≤ m from hm, ite_true]
        rw [Nat.factorial_succ (m + 1), Nat.factorial_succ m]
        push_cast
        field_simp
        ring

theorem survivorWeight_mem_stationaryLaws {r α β Ω : ℝ} (hr : 0 < r) (hΩ : 0 < Ω) (i : Fin 3) :
    survivorWeight r Ω i ∈ stationaryLaws (rateConstants r 0 α β Ω) :=
  ⟨survivorWeight_nonneg (mul_pos hr hΩ) i, hasSum_survivorWeight (mul_pos hr hΩ) i,
    isStationaryMasterSolution_survivorWeight hΩ i⟩

-- A birth–death balance with nonnegative injections `f` (`r, Ω > 0`): if `a ≥ 0` is summable and,
-- for `n ≥ 1`, `a n (r n + n (n - 1) / Ω) = a (n - 1) r (n - 1) + a (n + 1) (n + 1) n / Ω + f n`,
-- then the injections vanish and `a` is in detailed balance. The net upward flux from `n` to
-- `n + 1` is `f 1 + ⋯ + f n`; were it positive, `a n ≥ f k / (r n)` would not be summable.
theorem injection_eq_zero {r Ω : ℝ} (hr : 0 < r) (hΩ : 0 < Ω) {a f : ℕ → ℝ}
    (ha : ∀ n, 0 ≤ a n) (hf : ∀ n, 0 ≤ f n) (hsum : Summable a)
    (hbal : ∀ n, 1 ≤ n → a n * (r * n + n * ((n : ℝ) - 1) / Ω) =
      a (n - 1) * (r * ((n - 1 : ℕ) : ℝ)) + a (n + 1) * (((n : ℝ) + 1) * n / Ω) + f n) :
    (∀ n, 1 ≤ n → f n = 0) ∧ ∀ n, a (n + 1) * (((n : ℝ) + 1) * n / Ω) = a n * (r * n) := by
  set G : ℕ → ℝ := fun n => a n * (r * n) - a (n + 1) * (((n : ℝ) + 1) * n / Ω) with hG
  have hG0 : G 0 = 0 := by simp [hG]
  have hGs : ∀ n, G (n + 1) = G n + f (n + 1) := fun n => by
    have h := hbal (n + 1) (by omega)
    simp only [Nat.add_sub_cancel] at h
    simp only [hG]
    push_cast at h ⊢
    linear_combination h
  have hGmono : Monotone G := monotone_nat_of_le_succ fun n => by
    rw [hGs]; linarith [hf (n + 1)]
  have hfG : ∀ k n, 1 ≤ k → k ≤ n → f k ≤ G n := fun k n hk hkn => by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have h1 := hGs j
    have h2 := hGmono (Nat.zero_le j)
    have h3 := hGmono hkn
    linarith
  have hf0 : ∀ n, 1 ≤ n → f n = 0 := by
    intro k hk
    by_contra hne
    have hpos : 0 < f k := lt_of_le_of_ne (hf k) (Ne.symm hne)
    -- `a (m + k) ≥ f k / (r (m + k))`
    have hlow : ∀ m : ℕ, f k / r * (1 / ((m + k : ℕ) : ℝ)) ≤ a (m + k) := fun m => by
      have hmk : (0 : ℝ) < ((m + k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m + k)
      have hG' := hfG k (m + k) hk (by omega)
      have hnn : 0 ≤ a (m + k + 1) * ((((m + k : ℕ) : ℝ) + 1) * ((m + k : ℕ) : ℝ) / Ω) := by
        have := ha (m + k + 1); positivity
      have : f k ≤ a (m + k) * (r * ((m + k : ℕ) : ℝ)) := by
        simp only [hG] at hG'; linarith
      rw [mul_one_div, div_div, div_le_iff₀ (by positivity)]
      linarith
    have hs : Summable fun m : ℕ => f k / r * (1 / ((m + k : ℕ) : ℝ)) :=
      Summable.of_nonneg_of_le (fun m => by positivity) hlow
        ((summable_nat_add_iff k).2 hsum)
    have hs' : Summable fun m : ℕ => 1 / ((m + k : ℕ) : ℝ) := by
      have := hs.mul_left (r / f k)
      refine this.congr fun m => ?_
      field_simp
    have : Summable fun m : ℕ => 1 / (m : ℝ) :=
      (summable_nat_add_iff k).1 (by simpa [Nat.cast_add] using hs')
    exact Real.not_summable_one_div_natCast this
  refine ⟨hf0, fun n => ?_⟩
  have hGz : ∀ n, G n = 0 := fun n => by
    induction n with
    | zero => exact hG0
    | succ n ih => rw [hGs, ih, hf0 (n + 1) (by omega), add_zero]
  have := hGz n
  simp only [hG] at this
  linarith

-- For `r, Ω > 0` and `α, β ≥ 0`: on the axis of species `i`, a stationary law of the minimal model
-- has no inflow from the two-species states and is in detailed balance.
theorem axis_balance {r α β Ω : ℝ} (hr : 0 < r) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hΩ : 0 < Ω)
    {p : (Fin 3 → ℕ) → ℝ} (hp : p ∈ stationaryLaws (rateConstants r 0 α β Ω)) (i : Fin 3) :
    (∀ n, 1 ≤ n → p (Pi.single i n + Pi.single (i + 1) 1) * (β * n / Ω) +
      p (Pi.single i n + Pi.single (i + 2) 1) * (α * n / Ω) = 0) ∧
    ∀ n, p (Pi.single i (n + 1)) * (((n : ℝ) + 1) * n / Ω) = p (Pi.single i n) * (r * n) := by
  obtain ⟨hp0, hsum, hm⟩ := hp
  have hinj : Function.Injective (fun n : ℕ => (Pi.single i n : Fin 3 → ℕ)) :=
    fun a b h => by simpa using congrFun h i
  refine injection_eq_zero hr hΩ (a := fun n => p (Pi.single i n)) (fun n => hp0 _)
    (fun n => ?_) (hsum.summable.comp_injective hinj) fun n _ => ?_
  · have h1 := hp0 (Pi.single i n + Pi.single (i + 1) 1)
    have h2 := hp0 (Pi.single i n + Pi.single (i + 2) 1)
    positivity
  · have := master_single hm i n
    linarith

private theorem fin3_cases (k s : Fin 3) : s = k ∨ s = k + 1 ∨ s = k + 2 := by
  fin_cases k <;> fin_cases s <;> decide

-- Two cyclically adjacent species are present (in `Fin 3`, any two species are adjacent).
private def IsMixed (x : Fin 3 → ℕ) : Prop := ∃ k, 1 ≤ x k ∧ 1 ≤ x (k + 1)

private theorem trichotomy (x : Fin 3 → ℕ) :
    x = 0 ∨ IsMixed x ∨ ∃ i, 1 ≤ x i ∧ x (i + 1) = 0 ∧ x (i + 2) = 0 := by
  rcases Nat.eq_zero_or_pos (x 0) with h0 | h0 <;> rcases Nat.eq_zero_or_pos (x 1) with h1 | h1 <;>
    rcases Nat.eq_zero_or_pos (x 2) with h2 | h2
  · left; funext s; fin_cases s <;> simp [h0, h1, h2]
  · right; right; exact ⟨2, h2, h0, h1⟩
  · right; right; exact ⟨1, h1, h2, h0⟩
  · right; left; exact ⟨1, h1, h2⟩
  · right; right; exact ⟨0, h0, h1, h2⟩
  · right; left; exact ⟨2, h2, h0⟩
  · right; left; exact ⟨0, h0, h1⟩
  · right; left; exact ⟨0, h0, h1⟩

private theorem survivorWeight_eq_zero_of_isMixed {r Ω : ℝ} {x : Fin 3 → ℕ} (hx : IsMixed x)
    (j : Fin 3) : survivorWeight r Ω j x = 0 := by
  obtain ⟨k, hk, hk1⟩ := hx
  apply survivorWeight_eq_zero
  rcases fin3_cases k j with rfl | rfl | rfl
  · exact Or.inl hk1
  · right; rwa [add_one_add_two]
  · left; rwa [add_two_add_one]

private theorem eq_single_add_single {x : Fin 3 → ℕ} {k : Fin 3} (h0 : x k = 1) (h1 : x (k + 1) = 1)
    (h2 : x (k + 2) = 0) : x = Pi.single k 1 + Pi.single (k + 1) 1 := by
  funext s
  rcases fin3_cases k s with rfl | rfl | rfl
  · simp [(add_one_ne s).symm, h0]
  · simp [add_one_ne k, h1]
  · simp [add_two_ne k, add_two_ne_add_one k, h2]

-- For `r, Ω > 0`, `α, β ≥ 0` and `α + β > 0`, a stationary law of the minimal model vanishes at
-- every state with at least two species present.
private theorem eq_zero_of_isMixed {r α β Ω : ℝ} (hr : 0 < r) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hαβ : 0 < α + β) (hΩ : 0 < Ω) {p : (Fin 3 → ℕ) → ℝ}
    (hp : p ∈ stationaryLaws (rateConstants r 0 α β Ω)) {x : Fin 3 → ℕ} (hx : IsMixed x) :
    p x = 0 := by
  have hbal := axis_balance hr hα hβ hΩ hp
  obtain ⟨hp0, -, hm⟩ := hp
  -- a positive death rate from a two-species state whose target carries no mass
  have key : ∀ z j, p z = 0 → deathRate 0 α β Ω (z + Pi.single j 1) j ≠ 0 →
      p (z + Pi.single j 1) = 0 := fun z j hz hD => by
    have h := eq_zero_of_outflow_eq_zero hr.le le_rfl hα hβ hΩ hp0 hm
      (by rw [hz, zero_mul]) j
    exact (mul_eq_zero.1 h).resolve_right hD
  obtain ⟨n, hn⟩ : ∃ n, ∑ s, x s = n := ⟨_, rfl⟩
  induction n generalizing x with
  | zero =>
    obtain ⟨k, hk, -⟩ := hx
    have := Finset.single_le_sum (f := x) (fun s _ => Nat.zero_le _) (Finset.mem_univ k)
    omega
  | succ n ih =>
    obtain ⟨k, hk, hk1⟩ := hx
    by_cases hbig : ∃ j, 2 ≤ x j
    · obtain ⟨j, hj⟩ := hbig
      set z := x - Pi.single j 1
      have hzx : z + Pi.single j 1 = x := sub_single_add_single (by omega)
      have hzmix : IsMixed z := by
        refine ⟨k, ?_, ?_⟩
        · by_cases hjk : k = j
          · subst hjk; simp [z]; omega
          · simp only [z, sub_single_apply_of_ne hjk]; exact hk
        · by_cases hjk : k + 1 = j
          · subst hjk; simp [z]; omega
          · simp only [z, sub_single_apply_of_ne hjk]; exact hk1
      have hzn : ∑ s, z s = n := by
        have := total_add_single z j
        rw [hzx, hn] at this
        omega
      rw [← hzx]
      refine key z j (ih hzmix hzn) ?_
      rw [deathRate_add_single]
      have : (1 : ℝ) ≤ z j := by
        have : 1 ≤ z j := by simp [z]; omega
        exact_mod_cast this
      have : 0 < 0 + ((z j : ℝ) + α * z (j + 1) + β * z (j + 2)) / Ω := by positivity
      positivity
    · push Not at hbig
      have hk' : x k = 1 := by have := hbig k; omega
      have hk1' : x (k + 1) = 1 := by have := hbig (k + 1); omega
      rcases Nat.eq_zero_or_pos (x (k + 2)) with h2 | h2
      · -- `x = e_k + e_{k+1}`: no inflow into the axes of `k` and `k + 1`
        have hx' := eq_single_add_single hk' hk1' h2
        have hA := (hbal k).1 1 le_rfl
        have hB := (hbal (k + 1)).1 1 le_rfl
        rw [add_one_add_two, add_comm (Pi.single (k + 1) 1 : Fin 3 → ℕ) (Pi.single k 1)] at hB
        rw [← hx'] at hA hB
        have h1 := hp0 (Pi.single k 1 + Pi.single (k + 2) 1)
        have h2' := hp0 (Pi.single (k + 1) 1 + Pi.single (k + 1 + 1) 1)
        have hx0 := hp0 x
        simp only [Nat.cast_one, mul_one] at hA hB
        have hA' : p x * (β / Ω) = 0 := by
          have : 0 ≤ p (Pi.single k 1 + Pi.single (k + 2) 1) * (α / Ω) := by positivity
          have : 0 ≤ p x * (β / Ω) := by positivity
          linarith
        have hB' : p x * (α / Ω) = 0 := by
          have : 0 ≤ p (Pi.single (k + 1) 1 + Pi.single (k + 1 + 1) 1) * (β / Ω) := by
            positivity
          have : 0 ≤ p x * (α / Ω) := by positivity
          linarith
        have : p x * ((α + β) / Ω) = 0 := by rw [add_div, mul_add]; linarith
        exact (mul_eq_zero.1 this).resolve_right (by positivity)
      · -- all three species, one each: remove species `k`
        have hk2 : x (k + 2) = 1 := by have := hbig (k + 2); omega
        set z := x - Pi.single k 1
        have hzx : z + Pi.single k 1 = x := sub_single_add_single (by omega)
        have hzmix : IsMixed z := by
          refine ⟨k + 1, ?_, ?_⟩
          · simp only [z, sub_single_apply_of_ne (add_one_ne k)]; omega
          · rw [add_one_add_one]
            simp only [z, sub_single_apply_of_ne (add_two_ne k)]; omega
        have hzn : ∑ s, z s = n := by
          have := total_add_single z k
          rw [hzx, hn] at this
          omega
        rw [← hzx]
        refine key z k (ih hzmix hzn) ?_
        rw [deathRate_add_single]
        have hz0 : z k = 0 := by simp [z, hk']
        have hz1 : z (k + 1) = 1 := by
          simp only [z, sub_single_apply_of_ne (add_one_ne k)]; exact hk1'
        have hz2 : z (k + 2) = 1 := by
          simp only [z, sub_single_apply_of_ne (add_two_ne k)]; exact hk2
        rw [hz0, hz1, hz2]
        push_cast
        have : 0 < (α + β) / Ω := by positivity
        have : (0 + 1) * (0 + (0 + α * 1 + β * 1) / Ω) = (α + β) / Ω := by ring
        rw [this]
        positivity

theorem survivorWeight_single_one {r Ω : ℝ} (i : Fin 3) :
    survivorWeight r Ω i (Pi.single i 1) = r * Ω / (Real.exp (r * Ω) - 1) := by
  rw [survivorWeight_single]; simp

private theorem survivorWeight_single_one_pos {r Ω : ℝ} (hc : 0 < r * Ω) (i : Fin 3) :
    0 < survivorWeight r Ω i (Pi.single i 1) := by
  rw [survivorWeight_single_one]
  have : 0 < Real.exp (r * Ω) - 1 := by linarith [Real.add_one_lt_exp hc.ne']
  positivity

theorem survivorWeight_of_ne {r Ω : ℝ} {i j : Fin 3} (hij : j ≠ i) {x : Fin 3 → ℕ} (hx : 1 ≤ x i) :
    survivorWeight r Ω j x = 0 := by
  apply survivorWeight_eq_zero
  rcases fin3_cases j i with h | h | h
  · exact absurd h.symm hij
  · exact Or.inl (h ▸ hx)
  · exact Or.inr (h ▸ hx)

-- The weight of species `i` in a stationary law of the minimal model.
private noncomputable def axisWeight (r Ω : ℝ) (p : (Fin 3 → ℕ) → ℝ) (i : Fin 3) : ℝ :=
  p (Pi.single i 1) / survivorWeight r Ω i (Pi.single i 1)

-- For `r, Ω > 0` and `α, β ≥ 0`: on the axis of species `i`, a stationary law of the minimal model
-- is a multiple of the single-species weights of `i`.
private theorem single_eq_axisWeight_mul {r α β Ω : ℝ} (hr : 0 < r) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hΩ : 0 < Ω) {p : (Fin 3 → ℕ) → ℝ} (hp : p ∈ stationaryLaws (rateConstants r 0 α β Ω))
    (i : Fin 3) (m : ℕ) :
    p (Pi.single i (m + 1)) = axisWeight r Ω p i * survivorWeight r Ω i (Pi.single i (m + 1)) := by
  have hc : 0 < r * Ω := mul_pos hr hΩ
  have hq := (axis_balance hr hα hβ hΩ (survivorWeight_mem_stationaryLaws (α := α) (β := β) hr hΩ i)
    i).2
  have hpb := (axis_balance hr hα hβ hΩ hp i).2
  induction m with
  | zero =>
    unfold axisWeight
    rw [div_mul_cancel₀ _ (survivorWeight_single_one_pos hc i).ne']
  | succ m ih =>
    have hA : (((m + 1 : ℕ) : ℝ) + 1) * ((m + 1 : ℕ) : ℝ) / Ω ≠ 0 := by positivity
    have h1 := hpb (m + 1)
    have h2 := hq (m + 1)
    rw [ih] at h1
    have : p (Pi.single i (m + 1 + 1)) =
        axisWeight r Ω p i *
          (survivorWeight r Ω i (Pi.single i (m + 1)) * (r * ((m + 1 : ℕ) : ℝ))) /
          ((((m + 1 : ℕ) : ℝ) + 1) * ((m + 1 : ℕ) : ℝ) / Ω) := by
      rw [eq_div_iff hA, h1]; ring
    rw [this, ← h2]
    field_simp

-- For `r, Ω > 0`, `α, β ≥ 0` and `α + β > 0`, a stationary law of the minimal model is
-- `p 0 δ₀ + ∑_i wᵢ πᵢ`, with `πᵢ` the weights of species `i` and `wᵢ = axisWeight r Ω p i`.
private theorem eq_decomposition {r α β Ω : ℝ} (hr : 0 < r) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hαβ : 0 < α + β) (hΩ : 0 < Ω) {p : (Fin 3 → ℕ) → ℝ}
    (hp : p ∈ stationaryLaws (rateConstants r 0 α β Ω)) (x : Fin 3 → ℕ) :
    p x = p 0 * extinctionLaw x + ∑ i, axisWeight r Ω p i * survivorWeight r Ω i x := by
  rcases trichotomy x with rfl | hmix | ⟨i, hi, h1, h2⟩
  · simp [extinctionLaw, survivorWeight_zero]
  · have hx0 : x ≠ 0 := by
      obtain ⟨k, hk, -⟩ := hmix
      rintro rfl; simp at hk
    rw [eq_zero_of_isMixed hr hα hβ hαβ hΩ hp hmix]
    simp [extinctionLaw, hx0, survivorWeight_eq_zero_of_isMixed hmix]
  · have hx0 : x ≠ 0 := by rintro rfl; simp at hi
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [survivorWeight_of_ne hj hi, mul_zero])
      (fun h => absurd (Finset.mem_univ i) h)]
    have hx := eq_single_of h1 h2
    obtain ⟨m, hm⟩ : ∃ m, x i = m + 1 := ⟨x i - 1, by omega⟩
    rw [hm] at hx
    rw [hx, single_eq_axisWeight_mul hr hα hβ hΩ hp i m]
    simp [extinctionLaw]

private theorem axisWeight_nonneg {r Ω : ℝ} (hc : 0 < r * Ω) {p : (Fin 3 → ℕ) → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (i : Fin 3) : 0 ≤ axisWeight r Ω p i :=
  div_nonneg (hp0 _) (survivorWeight_single_one_pos hc i).le

private theorem weights_sum {r α β Ω : ℝ} (hr : 0 < r) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : 0 < α + β)
    (hΩ : 0 < Ω) {p : (Fin 3 → ℕ) → ℝ} (hp : p ∈ stationaryLaws (rateConstants r 0 α β Ω)) :
    p 0 + ∑ i, axisWeight r Ω p i = 1 := by
  have hc : 0 < r * Ω := mul_pos hr hΩ
  have h1 : HasSum (fun x => p 0 * extinctionLaw x) (p 0 * 1) :=
    (hasSum_ite_eq (0 : Fin 3 → ℕ) (1 : ℝ)).mul_left (p 0)
  have h2 : HasSum (fun x => ∑ i, axisWeight r Ω p i * survivorWeight r Ω i x)
      (∑ i, axisWeight r Ω p i * 1) :=
    hasSum_sum fun i _ => (hasSum_survivorWeight hc i).mul_left _
  have h3 := h1.add h2
  have h4 : HasSum p (p 0 * 1 + ∑ i, axisWeight r Ω p i * 1) :=
    h3.congr_fun fun x => eq_decomposition hr hα hβ hαβ hΩ hp x
  simpa using h4.unique hp.2.1 |>.symm.symm

theorem convex_stationaryLaws (κ : Reaction → ℝ) : Convex ℝ (stationaryLaws κ) := by
  intro p hp q hq a b ha hb hab
  refine ⟨fun x => ?_, ?_, fun x => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have := hp.1 x; have := hq.1 x; positivity
  · have h := (hp.2.1.const_smul a).add (hq.2.1.const_smul b)
    rw [smul_eq_mul, smul_eq_mul, mul_one, mul_one, hab] at h
    exact h
  · have hpx := hp.2.2 x
    have hqx := hq.2.2 x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [add_mul, mul_assoc, mul_assoc, hpx, hqx, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    ring

-- Proposition 2 (`r, Ω > 0`, `α, β ≥ 0`, `α + β > 0`): the stationary laws of the minimal model
-- are the mixtures of the four laws.
theorem stationaryLaws_eq_convexHull {r α β Ω : ℝ} (hr : 0 < r) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hαβ : 0 < α + β) (hΩ : 0 < Ω) :
    stationaryLaws (rateConstants r 0 α β Ω) = convexHull ℝ
      {extinctionLaw, survivorWeight r Ω 0, survivorWeight r Ω 1, survivorWeight r Ω 2} := by
  have hc : 0 < r * Ω := mul_pos hr hΩ
  apply le_antisymm
  · intro p hp
    set w : Fin 4 → ℝ := ![p 0, axisWeight r Ω p 0, axisWeight r Ω p 1, axisWeight r Ω p 2]
    set z : Fin 4 → (Fin 3 → ℕ) → ℝ :=
      ![extinctionLaw, survivorWeight r Ω 0, survivorWeight r Ω 1, survivorWeight r Ω 2]
    have hw0 : ∀ j ∈ (univ : Finset (Fin 4)), 0 ≤ w j := fun j _ => by
      fin_cases j
      · exact hp.1 0
      all_goals exact axisWeight_nonneg hc hp.1 _
    have hw1 : ∑ j ∈ (univ : Finset (Fin 4)), w j = 1 := by
      have := weights_sum hr hα hβ hαβ hΩ hp
      simp only [Fin.sum_univ_four, Fin.sum_univ_three] at this ⊢
      simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      linarith
    have hz : ∀ j ∈ (univ : Finset (Fin 4)), z j ∈
        ({extinctionLaw, survivorWeight r Ω 0, survivorWeight r Ω 1, survivorWeight r Ω 2} :
          Set ((Fin 3 → ℕ) → ℝ)) := fun j _ => by
      fin_cases j <;> simp [z]
    have hmem := (convex_convexHull ℝ _).sum_mem hw0 hw1
      (fun j hj => subset_convexHull ℝ _ (hz j hj))
    convert hmem using 1
    funext x
    rw [eq_decomposition hr hα hβ hαβ hΩ hp x]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four,
      Fin.sum_univ_three, w, z, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    ring
  · refine convexHull_min ?_ (convex_stationaryLaws _)
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨extinctionLaw_mem_stationaryLaws r 0 α β Ω, survivorWeight_mem_stationaryLaws hr hΩ 0,
      survivorWeight_mem_stationaryLaws hr hΩ 1, survivorWeight_mem_stationaryLaws hr hΩ 2⟩

private theorem eq_zero_of_mem_openSegment {μ ν₁ ν₂ : (Fin 3 → ℕ) → ℝ} (h₁ : ∀ x, 0 ≤ ν₁ x)
    (h₂ : ∀ x, 0 ≤ ν₂ x) (hμ : μ ∈ openSegment ℝ ν₁ ν₂) {x : Fin 3 → ℕ} (hx : μ x = 0) :
    ν₁ x = 0 ∧ ν₂ x = 0 := by
  obtain ⟨a, b, ha, hb, -, rfl⟩ := hμ
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx
  have := h₁ x; have := h₂ x
  have h1 : a * ν₁ x = 0 := by nlinarith [mul_nonneg ha.le (h₁ x), mul_nonneg hb.le (h₂ x)]
  have h2 : b * ν₂ x = 0 := by nlinarith [mul_nonneg ha.le (h₁ x), mul_nonneg hb.le (h₂ x)]
  exact ⟨(mul_eq_zero.1 h1).resolve_left ha.ne', (mul_eq_zero.1 h2).resolve_left hb.ne'⟩

-- Proposition 2 (`r, Ω > 0`, `α, β ≥ 0`, `α + β > 0`): the four laws are the extremal stationary
-- laws of the minimal model.
theorem extremePoints_stationaryLaws {r α β Ω : ℝ} (hr : 0 < r) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hαβ : 0 < α + β) (hΩ : 0 < Ω) :
    (stationaryLaws (rateConstants r 0 α β Ω)).extremePoints ℝ =
      {extinctionLaw, survivorWeight r Ω 0, survivorWeight r Ω 1, survivorWeight r Ω 2} := by
  have hc : 0 < r * Ω := mul_pos hr hΩ
  apply le_antisymm
  · rw [stationaryLaws_eq_convexHull hr hα hβ hαβ hΩ]
    exact extremePoints_convexHull_subset
  -- a stationary law with no mass at the states `e_j` is `δ₀`
  have hδ : ∀ ν ∈ stationaryLaws (rateConstants r 0 α β Ω), (∀ j, ν (Pi.single j 1) = 0) →
      ν = extinctionLaw := fun ν hν h => by
    have hw : ∀ j, axisWeight r Ω ν j = 0 := fun j => by simp [axisWeight, h j]
    have h1 := weights_sum hr hα hβ hαβ hΩ hν
    simp only [hw, Finset.sum_const_zero, add_zero] at h1
    funext x
    rw [eq_decomposition hr hα hβ hαβ hΩ hν x]
    simp [hw, h1]
  -- a stationary law with no mass at `0` and at the `e_j`, `j ≠ i`, is the weights of `i`
  have hq : ∀ i, ∀ ν ∈ stationaryLaws (rateConstants r 0 α β Ω), ν 0 = 0 →
      (∀ j, j ≠ i → ν (Pi.single j 1) = 0) → ν = survivorWeight r Ω i := fun i ν hν h0 h => by
    have hw : ∀ j, j ≠ i → axisWeight r Ω ν j = 0 := fun j hj => by simp [axisWeight, h j hj]
    have h1 := weights_sum hr hα hβ hαβ hΩ hν
    rw [h0, zero_add, Finset.sum_eq_single i (fun j _ hj => hw j hj)
      (fun h => absurd (Finset.mem_univ i) h)] at h1
    funext x
    rw [eq_decomposition hr hα hβ hαβ hΩ hν x, h0, zero_mul, zero_add,
      Finset.sum_eq_single i (fun j _ hj => by rw [hw j hj, zero_mul])
        (fun h => absurd (Finset.mem_univ i) h), h1, one_mul]
  have hqi : ∀ i, survivorWeight r Ω i ∈
      (stationaryLaws (rateConstants r 0 α β Ω)).extremePoints ℝ := fun i => by
    refine mem_extremePoints.2 ⟨survivorWeight_mem_stationaryLaws hr hΩ i,
      fun ν₁ h₁ ν₂ h₂ hμ => ?_⟩
    have h0 : survivorWeight r Ω i 0 = 0 := survivorWeight_zero r Ω i
    have hz : ∀ j, j ≠ i → survivorWeight r Ω i (Pi.single j 1) = 0 := fun j hj =>
      survivorWeight_of_ne (Ne.symm hj) (by simp)
    exact ⟨hq i ν₁ h₁ (eq_zero_of_mem_openSegment h₁.1 h₂.1 hμ h0).1
        fun j hj => (eq_zero_of_mem_openSegment h₁.1 h₂.1 hμ (hz j hj)).1,
      hq i ν₂ h₂ (eq_zero_of_mem_openSegment h₁.1 h₂.1 hμ h0).2
        fun j hj => (eq_zero_of_mem_openSegment h₁.1 h₂.1 hμ (hz j hj)).2⟩
  simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
  refine ⟨?_, hqi 0, hqi 1, hqi 2⟩
  refine mem_extremePoints.2 ⟨extinctionLaw_mem_stationaryLaws r 0 α β Ω,
    fun ν₁ h₁ ν₂ h₂ hμ => ?_⟩
  have hz : ∀ j, extinctionLaw (Pi.single j 1) = 0 := fun j => by
    simp only [extinctionLaw]
    rw [ite_eq_right]
    intro h; simpa using congrFun h j
  exact ⟨hδ ν₁ h₁ fun j => (eq_zero_of_mem_openSegment h₁.1 h₂.1 hμ (hz j)).1,
    hδ ν₂ h₂ fun j => (eq_zero_of_mem_openSegment h₁.1 h₂.1 hμ (hz j)).2⟩

theorem extinctionLaw_ne_survivorWeight (r Ω : ℝ) (i : Fin 3) :
    extinctionLaw ≠ survivorWeight r Ω i := fun h => by
  have := congrFun h 0
  simp [extinctionLaw, survivorWeight_zero] at this

theorem survivorWeight_ne {r Ω : ℝ} (hc : 0 < r * Ω) {i j : Fin 3} (hij : i ≠ j) :
    survivorWeight r Ω i ≠ survivorWeight r Ω j := fun h => by
  have h' := congrFun h (Pi.single i 1)
  rw [survivorWeight_of_ne (Ne.symm hij) (by simp)] at h'
  exact (survivorWeight_single_one_pos hc i).ne' h'

theorem ncard_four {r Ω : ℝ} (hc : 0 < r * Ω) :
    ({extinctionLaw, survivorWeight r Ω 0, survivorWeight r Ω 1, survivorWeight r Ω 2} :
      Set ((Fin 3 → ℕ) → ℝ)).ncard = 4 := by
  have h1 : extinctionLaw ∉ ({survivorWeight r Ω 0, survivorWeight r Ω 1, survivorWeight r Ω 2} :
      Set ((Fin 3 → ℕ) → ℝ)) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨extinctionLaw_ne_survivorWeight r Ω 0, extinctionLaw_ne_survivorWeight r Ω 1,
      extinctionLaw_ne_survivorWeight r Ω 2⟩
  have h2 : survivorWeight r Ω 0 ∉ ({survivorWeight r Ω 1, survivorWeight r Ω 2} :
      Set ((Fin 3 → ℕ) → ℝ)) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨survivorWeight_ne hc (by decide), survivorWeight_ne hc (by decide)⟩
  rw [Set.ncard_insert_of_notMem h1, Set.ncard_insert_of_notMem h2,
    Set.ncard_pair (survivorWeight_ne hc (by decide))]

open MeasureTheory ProbabilityTheory in
-- For `r Ω > 0`, the weights of species `i` on its axis are the masses of the Poisson law
-- `Po(r Ω)` conditioned on `N ≥ 1`.
theorem survivorWeight_single_eq_cond {r Ω : ℝ} (hc : 0 < r * Ω) (i : Fin 3) (n : ℕ) :
    survivorWeight r Ω i (Pi.single i n) =
      ((poissonMeasure (Real.toNNReal (r * Ω)))[|Set.Ici 1]).real {n} := by
  rw [poissonMeasure_cond_real_Ici_one_singleton (Real.toNNReal_pos.2 hc), survivorWeight_single,
    Real.coe_toNNReal _ hc.le]

/-- **Mean-field vector field of the May–Leonard models.** For a growth rate `r`, competition
coefficients `α`, `β` and a system size `Ω`, the map
`N ↦ (N_i (r - N_i / Ω - (α / Ω) N_{i+1} - (β / Ω) N_{i+2}))_i` on `ℝ³`, the right-hand side of
the mean-field equations. Lean's `x / 0 = 0` applies when `Ω = 0`.

Source: N. W. Barendregt, P. J. Thomas, J. Math. Biol. 86 (2023), 30, Eqs. (3)–(4). -/
noncomputable def meanField (r α β Ω : ℝ) (N : Fin 3 → ℝ) : Fin 3 → ℝ := fun i =>
  N i * (r - N i / Ω - α / Ω * N (i + 1) - β / Ω * N (i + 2))

theorem massActionField_eq_meanField (b d α β Ω : ℝ) (N : Fin 3 → ℝ) :
    network.massActionField (rateConstants b d α β Ω) N = meanField (b - d) α β Ω N := by
  funext s
  simp only [ReactionNetwork.massActionField, sum_reaction]
  fin_cases s <;>
    simp [network, rateConstants, meanField, Fin.sum_univ_three, Fin.prod_univ_three,
      Pi.single_apply] <;> ring

/-! ### Almost sure extinction in the general variance model -/

theorem rateConstants_nonneg {b d α β Ω : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hΩ : 0 ≤ Ω) : ∀ r, 0 ≤ rateConstants b d α β Ω r
  | .birth _ => hb
  | .death _ => hd
  | .homocidal _ => by simp only [rateConstants]; positivity
  | .killedByNext _ => by simp only [rateConstants]; positivity
  | .killedBySecond _ => by simp only [rateConstants]; positivity

private theorem total_fire {r : Reaction} {x : Fin 3 → ℕ} (h : network.src r ≤ x) :
    ((∑ s, fire network r x s : ℕ) : ℝ) =
      ∑ s, (x s : ℝ) - ∑ s, (network.src r s : ℝ) + ∑ s, (network.prod r s : ℝ) := by
  simp only [fire, ReactionNetwork.fire]
  push_cast [Nat.cast_sub (h _)]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]

private theorem sum_single_cast (i : Fin 3) (k : ℕ) :
    ∑ s, ((Pi.single i k : Fin 3 → ℕ) s : ℝ) = k := by
  rw [← Nat.cast_sum, Finset.sum_pi_single']
  simp

-- The generator of the total population: births minus deaths.
theorem generator_total (b d α β Ω : ℝ) (hκ : ∀ r, 0 ≤ rateConstants b d α β Ω r)
    (x : Fin 3 → ℕ) :
    (massAction network (rateConstants b d α β Ω) hκ).generator
        (fun y => ((∑ s, y s : ℕ) : ℝ)) x =
      ∑ i, (b * x i - deathRate d α β Ω x i) := by
  simp only [StochasticCRN.generator, jump_massAction]
  have hterm : ∀ r, (massAction network (rateConstants b d α β Ω) hκ).propensity r x *
      (((∑ s, fire network r x s : ℕ) : ℝ) - ((∑ s, x s : ℕ) : ℝ)) =
      propensity network (rateConstants b d α β Ω) r x *
        (∑ s, (network.prod r s : ℝ) - ∑ s, (network.src r s : ℝ)) := fun r => by
    change propensity network (rateConstants b d α β Ω) r x * _ = _
    by_cases hle : network.src r ≤ x
    · rw [total_fire hle]; push_cast; ring
    · rw [propensity_eq_zero_of_not_le network hle, zero_mul, zero_mul]
  rw [Finset.sum_congr rfl fun r _ => hterm r, sum_reaction]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [propensity_birth, propensity_death, propensity_homocidal, propensity_killedByNext,
    propensity_killedBySecond]
  simp only [network, rateConstants, deathRate, Pi.add_apply, Nat.cast_add,
    Finset.sum_add_distrib, sum_single_cast, Pi.zero_apply, Nat.cast_zero, Finset.sum_const_zero]
  push_cast
  ring

private theorem finite_total_le (n : ℕ) : {x : Fin 3 → ℕ | ∑ s, x s ≤ n}.Finite := by
  refine (Fintype.piFinset fun _ : Fin 3 => Finset.range (n + 1)).finite_toSet.subset ?_
  intro x hx
  rw [Finset.mem_coe, Fintype.mem_piFinset]
  intro s
  rw [Finset.mem_range]
  have := Finset.single_le_sum (f := x) (fun s _ => Nat.zero_le _) (Finset.mem_univ s)
  have hx' : ∑ s, x s ≤ n := hx
  omega

-- Proposition 1 (`b, α, β ≥ 0`, `d, Ω > 0`): the jump chain reaches `(0, 0, 0)` almost surely.
theorem hitProb_gv_eq_one {b d α β Ω : ℝ} (hd : 0 < d) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hΩ : 0 < Ω)
    (hκ : ∀ r, 0 ≤ rateConstants b d α β Ω r) (x₀ : Fin 3 → ℕ) :
    hitProb (massAction network (rateConstants b d α β Ω) hκ).jumpPMF 0 x₀ = 1 := by
  set M := massAction network (rateConstants b d α β Ω) hκ
  obtain ⟨m, hm⟩ : ∃ m : ℕ, 3 * (b * Ω + 1) ≤ m := ⟨⌈3 * (b * Ω + 1)⌉₊, Nat.le_ceil _⟩
  refine hitProb_eq_one_of_drift M (fun y => ∑ s, y s) finite_total_le (fun x hx => ?_)
    (m := m) (fun x hmx => ?_) x₀
  · obtain ⟨j, hj⟩ := exists_pos_of_ne_zero hx
    refine ⟨.death j, ?_, ?_⟩
    · change 0 < propensity network (rateConstants b d α β Ω) (.death j) x
      rw [propensity_death]
      have : (1 : ℝ) ≤ x j := by exact_mod_cast hj
      simp only [rateConstants]
      positivity
    · show ∑ s, M.jump (.death j) x s < ∑ s, x s
      rw [jump_massAction]
      have hf : fire network (.death j) x = x - Pi.single j 1 := by
        funext s; simp [fire, ReactionNetwork.fire, network]
      rw [hf]
      have := total_add_single (x - Pi.single j 1) j
      rw [sub_single_add_single hj] at this
      omega
  · rw [generator_total]
    set n : ℝ := ∑ s, (x s : ℝ) with hn
    have hnm : (m : ℝ) ≤ n := by
      rw [hn]; exact_mod_cast hmx
    have hD : ∀ i, x i * ((x i : ℝ) - 1) / Ω ≤ deathRate d α β Ω x i := fun i => by
      unfold deathRate
      have h1 : (0 : ℝ) ≤ x i := Nat.cast_nonneg _
      have h2 : 0 ≤ (α * x (i + 1) + β * x (i + 2)) / Ω := by positivity
      have : x i * (d + ((x i : ℝ) - 1 + α * x (i + 1) + β * x (i + 2)) / Ω) =
          d * x i + x i * ((x i : ℝ) - 1) / Ω + x i * ((α * x (i + 1) + β * x (i + 2)) / Ω) := by
        ring
      rw [this]
      have : 0 ≤ d * x i := by positivity
      have : 0 ≤ (x i : ℝ) * ((α * x (i + 1) + β * x (i + 2)) / Ω) := by positivity
      linarith
    have hsq : n ^ 2 / 3 - n ≤ ∑ i, (x i : ℝ) * ((x i : ℝ) - 1) := by
      rw [hn]
      simp only [Fin.sum_univ_three]
      nlinarith [sq_nonneg ((x 0 : ℝ) - x 1), sq_nonneg ((x 1 : ℝ) - x 2),
        sq_nonneg ((x 0 : ℝ) - x 2)]
    have hsum : ∑ i, (b * x i - deathRate d α β Ω x i) ≤
        b * n - (n ^ 2 / 3 - n) / Ω := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← hn]
      have : (n ^ 2 / 3 - n) / Ω ≤ ∑ i, deathRate d α β Ω x i := by
        calc (n ^ 2 / 3 - n) / Ω ≤ (∑ i, (x i : ℝ) * ((x i : ℝ) - 1)) / Ω :=
              div_le_div_of_nonneg_right hsq hΩ.le
          _ = ∑ i, (x i : ℝ) * ((x i : ℝ) - 1) / Ω := by rw [Finset.sum_div]
          _ ≤ ∑ i, deathRate d α β Ω x i := Finset.sum_le_sum fun i _ => hD i
      linarith
    have hn0 : 0 ≤ n := by rw [hn]; positivity
    have : b * n ≤ (n ^ 2 / 3 - n) / Ω := by
      rw [le_div_iff₀ hΩ]
      nlinarith
    linarith

-- Proposition 1 (`b, α, β ≥ 0`, `d, Ω > 0`): the path is eventually `(0, 0, 0)` almost surely.
theorem ae_path_gv_eq_zero {b d α β Ω : ℝ} (hd : 0 < d) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hΩ : 0 < Ω) (hκ : ∀ r, 0 ≤ rateConstants b d α β Ω r) (x₀ : Fin 3 → ℕ) :
    ∀ᵐ ω ∂(massAction network (rateConstants b d α β Ω) hκ).inputMeasure,
      ∃ t₀, ∀ t, t₀ ≤ t → (massAction network (rateConstants b d α β Ω) hκ).path x₀ ω t = 0 := by
  refine ae_exists_forall_path_eq _ ?_ (hitProb_gv_eq_one hd hα hβ hΩ hκ x₀)
  change ∑ r, propensity network (rateConstants b d α β Ω) r 0 = 0
  rw [sum_propensity]
  simp [deathRate]

/-! ### Both propositions -/

open MeasureTheory ProbabilityTheory in
/-- **Extinction and single-species persistence in stochastic May–Leonard models.** Let `Ω > 0`,
`r > 0` and `α, β ≥ 0`.

* *Mean field.* For every death rate `d`, the general variance network (birth rate `r + d`,
  death rate `d`) and the minimal network (birth rate `r`, no individual death) both have the
  mass-action vector field `meanField r α β Ω`: their mean-field equations are
  `dN_i/dt = N_i (r - N_i/Ω - α N_{i+1}/Ω - β N_{i+2}/Ω)`.
* *Total extinction (Proposition 1).* If `d > 0`, the point mass `δ_{(0,0,0)}` is the unique
  stationary distribution of the general variance model, and from every initial state the path
  of its stochastic mass-action chain almost surely reaches `(0, 0, 0)` at a finite time and stays
  there.
* *Single-species persistence (Proposition 2).* If `α + β > 0`, the stationary distributions of
  the minimal model are exactly the convex combinations of `δ_{(0,0,0)}` and the single-species
  laws `survivorWeight r Ω i` of the three species; these four are distinct and are exactly its
  extremal stationary distributions; and on the axis of species `i`, `survivorWeight r Ω i` is
  the zero-truncated Poisson law with parameter `r Ω`, the Poisson law `Po(r Ω)` conditioned on
  `N ≥ 1`.

Here a stationary distribution is a probability solution of the stationary master equation
(`stationaryLaws`).

Source: N. W. Barendregt, P. J. Thomas, J. Math. Biol. 86 (2023), 30, Eqs. (3)–(15) and
Propositions 1–2, with proofs in Appendices B–C. Three points are stated here in corrected or
completed form. The almost sure extinction is the reading of Proposition 1 that the source gives
after it, proved here by a Foster–Lyapunov argument. The hypothesis `α + β > 0` is added: without
competition, products of single-species laws are stationary too. The source's Proposition 2 speaks
of "four distinct stationary distributions", and its remark after Appendix C of "the only possible
stationary distributions", which their mixtures, stationary too, contradict as written; the
convex-hull and extremal form here is the corrected statement. -/
theorem extinction_and_persistence {r α β Ω : ℝ} (hr : 0 < r) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hΩ : 0 < Ω) :
    (∀ d N, network.massActionField (rateConstants (r + d) d α β Ω) N = meanField r α β Ω N) ∧
    (∀ N, network.massActionField (rateConstants r 0 α β Ω) N = meanField r α β Ω N) ∧
    (∀ d (hd : 0 < d),
      stationaryLaws (rateConstants (r + d) d α β Ω) = {extinctionLaw} ∧
      ∀ x₀ : Fin 3 → ℕ, ∀ᵐ ω ∂(massAction network (rateConstants (r + d) d α β Ω)
          (rateConstants_nonneg (add_nonneg hr.le hd.le) hd.le hα hβ hΩ.le)).inputMeasure,
        ∃ t₀, ∀ t, t₀ ≤ t → (massAction network (rateConstants (r + d) d α β Ω)
          (rateConstants_nonneg (add_nonneg hr.le hd.le) hd.le hα hβ hΩ.le)).path x₀ ω t = 0) ∧
    (0 < α + β →
      stationaryLaws (rateConstants r 0 α β Ω) = convexHull ℝ
        {extinctionLaw, survivorWeight r Ω 0, survivorWeight r Ω 1, survivorWeight r Ω 2} ∧
      (stationaryLaws (rateConstants r 0 α β Ω)).extremePoints ℝ =
        {extinctionLaw, survivorWeight r Ω 0, survivorWeight r Ω 1, survivorWeight r Ω 2} ∧
      ({extinctionLaw, survivorWeight r Ω 0, survivorWeight r Ω 1, survivorWeight r Ω 2} :
        Set ((Fin 3 → ℕ) → ℝ)).ncard = 4 ∧
      ∀ i n, survivorWeight r Ω i (Pi.single i n) =
        ((poissonMeasure (Real.toNNReal (r * Ω)))[|Set.Ici 1]).real {n}) := by
  have hc : 0 < r * Ω := mul_pos hr hΩ
  refine ⟨fun d N => ?_, fun N => ?_, fun d hd => ⟨?_, fun x₀ => ?_⟩, fun hαβ => ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [massActionField_eq_meanField, add_sub_cancel_right]
  · rw [massActionField_eq_meanField, sub_zero]
  · exact stationaryLaws_eq_singleton (add_nonneg hr.le hd.le) hd hα hβ hΩ
  · exact ae_path_gv_eq_zero hd hα hβ hΩ _ x₀
  · exact stationaryLaws_eq_convexHull hr hα hβ hαβ hΩ
  · exact extremePoints_stationaryLaws hr hα hβ hαβ hΩ
  · exact ncard_four hc
  · exact fun i n => survivorWeight_single_eq_cond hc i n

end Domains.Biology.Dynamics.StochasticMayLeonard

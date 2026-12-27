/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.Logistic
import Domains.Biology.Dynamics.LotkaVolterraInvasionGraph
import MathlibExt.LinearAlgebra.Matrix.QuadraticFormCongruence
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.Transform
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for invasion graphs and connections of Lotka–Volterra systems

* No species (`Fin 0`), for all growth rates and interaction matrices: the empty community is
  admissible, both graphs have the loop `∅ → ∅`, and `0` is a globally asymptotically stable
  stationary point of the face of `∅`.
* One logistic species, `u' = u (β - u)`:
  - `{0}` is not admissible when `β ≤ 0`; `∅` is admissible with `u*(∅) = 0`, and for `β > 0` the
    community `{0}` is admissible with `u*({0}) = β`;
  - for `β > 0` the invasion graph has the edge `∅ → {0}` and not `{0} → ∅`;
  - the invasion graph has the loop `∅ → ∅` for every `β`, and the loop `{0} → {0}` for `β > 0`;
  - the graph of connections has the loop `∅ → ∅` for every `β`;
  - for `β > 0` the graph of connections has the edge `∅ → {0}`;
  - for `β > 0`, `0` is not a globally asymptotically stable stationary point of the face of `{0}`
    (the whole closed half-line);
  - for `β ≤ 0`, the invasion rate of the species into `{0}` is `β`.
* Two species in symmetric competition, `u₀' = u₀ (2 - 2 u₀ - u₁)`,
  `u₁' = u₁ (2 - u₀ - 2 u₁)`:
  - the interaction matrix and its principal submatrix on `{1}` are Volterra–Lyapunov stable;
  - `(1, 0)` is an equilibrium of `{0}`, the chosen equilibrium of `{0, 1}` is `(2/3, 2/3)`, and the
    invasion rate of the second species into `{0}` is `1`;
  - the invasion graph has the edge `{0} → {0, 1}` and not `{0, 1} → {0}`;
  - both graphs have the loop `{0, 1} → {0, 1}`.
-/

namespace DomainsTest.Biology.Dynamics.LotkaVolterraInvasionGraph

open Domains.Biology.Dynamics.LotkaVolterraInvasionGraph
open MathlibExt.Biology.Dynamics.ReplicatorLotkaVolterra (lvField)
open WantedExt.Biology.Biophysics.SecantCriterionWanted (IsDiagonallyStable)
open MathlibExt.Biology.Dynamics.Logistic (logistic hasDerivAt_logistic logistic_denom_pos
  tendsto_logistic_atTop)
open MathlibExt.LinearAlgebra.Matrix.QuadraticFormCongruence (posDef_two_by_two_of_pos)
open Filter Matrix Set
open scoped Topology

/-! ### No species -/

-- With no species, the empty community is admissible and carries a loop in both graphs.
example (b : Fin 0 → ℝ) (A : Matrix (Fin 0) (Fin 0) ℝ) :
    ∃ h : (∅ : Finset (Fin 0)) ∈ admissibleCommunities b A,
      (lvInvasionGraph b A).Adj ⟨∅, h⟩ ⟨∅, h⟩ ∧ (connectionGraph b A).Adj ⟨∅, h⟩ ⟨∅, h⟩ := by
  have h : (∅ : Finset (Fin 0)) ∈ admissibleCommunities b A :=
    mem_admissibleCommunities_iff.2
      ⟨0, isCommunityEquilibrium_iff.2 ⟨Subsingleton.elim _ _, le_rfl, fun i => i.elim0⟩⟩
  exact ⟨h, lvInvasionGraph_adj_self _, connectionGraph_adj_self _⟩

-- With no species, `0` is a GASS of the face of `∅`: every point of `Fin 0 → ℝ` is `0`.
example (b : Fin 0 → ℝ) (A : Matrix (Fin 0) (Fin 0) ℝ) : IsFaceGASS b A ∅ 0 := by
  refine isFaceGASS_iff.2 ⟨Subsingleton.elim _ _, le_rfl, fun i => i.elim0,
    fun ε hε => ⟨1, one_pos, fun γ _ _ _ _ t _ => ?_⟩, fun γ _ _ _ _ => ?_⟩
  · rw [Subsingleton.elim (γ t) 0, dist_self]
    exact hε
  · rw [show γ = fun _ => 0 from funext fun _ => Subsingleton.elim _ _]
    exact tendsto_const_nhds

/-! ### One logistic species -/

section Logistic

variable {β : ℝ}

private theorem logistic_field (u : Fin 1 → ℝ) (i : Fin 1) :
    lvField (fun _ => β) !![-1] u i = u 0 * (β - u 0) := by
  obtain rfl := Subsingleton.elim i 0
  have h : (!![-1] : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = -1 := rfl
  simp only [lvField, Fin.sum_univ_one, h]
  ring

private theorem logistic_empty_mem :
    (∅ : Finset (Fin 1)) ∈ admissibleCommunities (fun _ => β) !![-1] :=
  mem_admissibleCommunities_iff.2
    ⟨0, isCommunityEquilibrium_iff.2 ⟨funext fun i => by simp [logistic_field], le_rfl,
      fun i => by simp⟩⟩

private theorem logistic_single_mem (hβ : 0 < β) :
    ({0} : Finset (Fin 1)) ∈ admissibleCommunities (fun _ => β) !![-1] :=
  mem_admissibleCommunities_iff.2
    ⟨fun _ => β, isCommunityEquilibrium_iff.2 ⟨funext fun i => by simp [logistic_field],
      fun _ => hβ.le, fun i => by obtain rfl := Subsingleton.elim i 0; simp [hβ]⟩⟩

-- Without a positive growth rate the species has no positive equilibrium.
private theorem logistic_single_notMem (hβ : β ≤ 0) :
    ({0} : Finset (Fin 1)) ∉ admissibleCommunities (fun _ => β) !![-1] := by
  rw [mem_admissibleCommunities_iff]
  rintro ⟨u, hu⟩
  have hpos : 0 < u 0 := ((isCommunityEquilibrium_iff.1 hu).2.2 0).2 (Finset.mem_singleton_self 0)
  have hgrowth := hu.growth_eq_zero (Finset.mem_singleton_self 0)
  simp at hgrowth
  linarith

-- For `β ≤ 0`, the chosen equilibrium of `{0}` is `0`, and the invasion rate into `{0}` is `β`.
example (hβ : β ≤ 0) : invasionRate (fun _ => β) !![-1] {0} 0 = β := by
  rw [invasionRate_def, communityEquilibrium_of_notMem (logistic_single_notMem hβ)]
  simp

private theorem logistic_equilibrium_empty :
    communityEquilibrium (fun _ => β) !![-1] ∅ = 0 :=
  funext fun i =>
    (isCommunityEquilibrium_communityEquilibrium logistic_empty_mem).eq_zero_of_notMem
      (Finset.notMem_empty i)

private theorem logistic_equilibrium_single (hβ : 0 < β) :
    communityEquilibrium (fun _ => β) !![-1] {0} = fun _ => β := by
  have hu := isCommunityEquilibrium_communityEquilibrium (logistic_single_mem hβ)
  have hgrowth := hu.growth_eq_zero (Finset.mem_singleton_self 0)
  simp at hgrowth
  funext i
  obtain rfl := Subsingleton.elim i 0
  linarith

-- The invasion graph has the edge `∅ → {0}` ...
example (hβ : 0 < β) :
    (lvInvasionGraph (fun _ => β) !![-1]).Adj ⟨∅, logistic_empty_mem⟩
      ⟨{0}, logistic_single_mem hβ⟩ := by
  refine lvInvasionGraph_adj.2 ⟨fun j _ => ?_, fun i hi => ?_⟩
  · simpa using hβ
  · simp at hi

-- ... and not the reverse edge `{0} → ∅`.
example (hβ : 0 < β) :
    ¬(lvInvasionGraph (fun _ => β) !![-1]).Adj ⟨{0}, logistic_single_mem hβ⟩
      ⟨∅, logistic_empty_mem⟩ := by
  intro hadj
  have := (lvInvasionGraph_adj.1 hadj).2 0 (by simp)
  simp at this
  linarith

-- The invasion graph has the loop `∅ → ∅` for every `β` ...
example : (lvInvasionGraph (fun _ => β) !![-1]).Adj ⟨∅, logistic_empty_mem⟩
    ⟨∅, logistic_empty_mem⟩ :=
  lvInvasionGraph_adj.2 ⟨fun j hj => by simp at hj, fun i hi => by simp at hi⟩

-- ... and the loop `{0} → {0}` for `β > 0`.
example (hβ : 0 < β) : (lvInvasionGraph (fun _ => β) !![-1]).Adj ⟨{0}, logistic_single_mem hβ⟩
    ⟨{0}, logistic_single_mem hβ⟩ :=
  lvInvasionGraph_adj.2 ⟨fun j hj => by simp at hj, fun i hi => by simp at hi⟩

-- The graph of connections has the loop `∅ → ∅`, given by the zero solution.
example : (connectionGraph (fun _ => β) !![-1]).Adj ⟨∅, logistic_empty_mem⟩
    ⟨∅, logistic_empty_mem⟩ := by
  rw [connectionGraph_adj, hasConnectingSolution_iff]
  simp only [logistic_equilibrium_empty]
  have h0 : lvField (fun _ => β) !![-1] 0 = 0 := funext fun i => by simp [logistic_field]
  exact ⟨fun _ => 0, isIntegralCurve_const fun _ => h0, fun _ => le_rfl, tendsto_const_nhds,
    tendsto_const_nhds⟩

-- The graph of connections has the edge `∅ → {0}`: the logistic curve with rate and carrying
-- capacity `β` through `β / 2` leaves `0` at `-∞` and reaches `β` at `+∞`.
example (hβ : 0 < β) :
    (connectionGraph (fun _ => β) !![-1]).Adj ⟨∅, logistic_empty_mem⟩
      ⟨{0}, logistic_single_mem hβ⟩ := by
  rw [connectionGraph_adj, hasConnectingSolution_iff]
  simp only [logistic_equilibrium_empty, logistic_equilibrium_single hβ]
  have hx₀ : 0 < β / 2 := half_pos hβ
  have hden (t : ℝ) : 0 < β + β / 2 * (Real.exp (β * t) - 1) :=
    logistic_denom_pos hβ hx₀ (Or.inr (by linarith))
  refine ⟨fun t _ => logistic β β (β / 2) t, fun t => hasDerivAt_pi.2 fun i => ?_,
    fun t _ => div_nonneg (by positivity) (hden t).le, tendsto_pi_nhds.2 fun _ => ?_,
    tendsto_pi_nhds.2 fun _ => tendsto_logistic_atTop hβ hx₀⟩
  · convert hasDerivAt_logistic hβ.ne' (hden t).ne' using 1
    simp only [logistic_field]
    field_simp
  · have he : Tendsto (fun t : ℝ => Real.exp (β * t)) atBot (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hβ)
    have h := (he.const_mul (β * (β / 2))).div (((he.sub_const 1).const_mul (β / 2)).const_add β)
      (by linarith)
    simp only [mul_zero, zero_div] at h
    exact h

-- For `β > 0`, `0` is not a GASS of the face of `{0}`: the constant solution at `β` starts in the
-- face and does not tend to `0`.
example (hβ : 0 < β) : ¬IsFaceGASS (fun _ => β) !![-1] {0} 0 := by
  rw [isFaceGASS_iff]
  rintro ⟨-, -, -, -, h⟩
  have hβeq : lvField (fun _ => β) !![-1] (fun _ => β) = 0 :=
    funext fun i => by simp [logistic_field]
  have hlim := h (fun _ _ => β) ((isIntegralCurve_const fun _ => hβeq).isIntegralCurveOn _)
    (fun _ => hβ.le) (fun i hi => absurd (Subsingleton.elim i 0) (by simpa using hi))
    (fun i hi => by simp at hi)
  have := congrFun (tendsto_nhds_unique tendsto_const_nhds hlim) 0
  simp only [Pi.zero_apply] at this
  linarith

end Logistic

/-! ### Two species in symmetric competition -/

section Competition

-- The interaction matrix and the growth rates of the two competitors.
local notation "competitionMatrix" => (!![-2, -1; -1, -2] : Matrix (Fin 2) (Fin 2) ℝ)
local notation "competitionRates" => (fun _ : Fin 2 => (2 : ℝ))

private theorem competition_quadratic :
    -(diagonal (fun _ => 1) * competitionMatrix + competitionMatrixᵀ * diagonal fun _ => 1) =
      !![4, 2; 2, 4] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Function.swap, Matrix.vecHead, Matrix.vecTail]

private theorem competition_isDiagonallyStable : IsDiagonallyStable competitionMatrix :=
  ⟨fun _ => 1, fun _ => one_pos, by
    rw [competition_quadratic]
    exact posDef_two_by_two_of_pos 4 2 4 (by norm_num) (by norm_num)⟩

-- Its one-species principal submatrix inherits the stability.
example : IsDiagonallyStable
    (Matrix.submatrix competitionMatrix ((↑) : ({1} : Finset (Fin 2)) → Fin 2) (↑)) :=
  isDiagonallyStable_submatrix competition_isDiagonallyStable Subtype.val_injective

private theorem competition_single_eq :
    IsCommunityEquilibrium competitionRates competitionMatrix {0} ![1, 0] := by
  refine isCommunityEquilibrium_iff.2 ⟨funext fun i => ?_, fun i => ?_, fun i => ?_⟩ <;>
    fin_cases i <;> norm_num [lvField, Fin.sum_univ_two]

private theorem competition_pair_eq :
    IsCommunityEquilibrium competitionRates competitionMatrix {0, 1} ![2 / 3, 2 / 3] := by
  refine isCommunityEquilibrium_iff.2 ⟨funext fun i => ?_, fun i => ?_, fun i => ?_⟩ <;>
    fin_cases i <;> norm_num [lvField, Fin.sum_univ_two]

private theorem competition_single_mem :
    ({0} : Finset (Fin 2)) ∈ admissibleCommunities competitionRates competitionMatrix :=
  mem_admissibleCommunities_iff.2 ⟨_, competition_single_eq⟩

private theorem competition_pair_mem :
    ({0, 1} : Finset (Fin 2)) ∈ admissibleCommunities competitionRates competitionMatrix :=
  mem_admissibleCommunities_iff.2 ⟨_, competition_pair_eq⟩

-- The coexistence equilibrium is `(2/3, 2/3)`.
example : communityEquilibrium competitionRates competitionMatrix {0, 1} = ![2 / 3, 2 / 3] :=
  communityEquilibrium_eq competition_isDiagonallyStable competition_pair_eq

-- The second species invades the first species' equilibrium `(1, 0)` at rate `1`.
private theorem competition_invasionRate :
    invasionRate competitionRates competitionMatrix {0} 1 = 1 := by
  rw [invasionRate_def,
    communityEquilibrium_eq competition_isDiagonallyStable competition_single_eq]
  norm_num

-- The invasion graph has the edge `{0} → {0, 1}` ...
example :
    (lvInvasionGraph competitionRates competitionMatrix).Adj ⟨{0}, competition_single_mem⟩
      ⟨{0, 1}, competition_pair_mem⟩ := by
  refine lvInvasionGraph_adj.2 ⟨fun j hj => ?_, fun i hi => ?_⟩
  · rw [show ({0, 1} : Finset (Fin 2)) \ {0} = {1} by decide, Finset.mem_singleton] at hj
    rw [hj, competition_invasionRate]
    exact one_pos
  · rw [show ({0} : Finset (Fin 2)) \ {0, 1} = ∅ by decide] at hi
    simp at hi

-- ... and not the reverse edge `{0, 1} → {0}`, as the second species can reinvade.
example :
    ¬(lvInvasionGraph competitionRates competitionMatrix).Adj ⟨{0, 1}, competition_pair_mem⟩
      ⟨{0}, competition_single_mem⟩ := by
  intro hadj
  have := (lvInvasionGraph_adj.1 hadj).2 1 (by decide)
  rw [competition_invasionRate] at this
  norm_num at this

-- Both graphs have the loop `{0, 1} → {0, 1}`.
example :
    (lvInvasionGraph competitionRates competitionMatrix).Adj ⟨{0, 1}, competition_pair_mem⟩
        ⟨{0, 1}, competition_pair_mem⟩ ∧
      (connectionGraph competitionRates competitionMatrix).Adj ⟨{0, 1}, competition_pair_mem⟩
        ⟨{0, 1}, competition_pair_mem⟩ :=
  ⟨lvInvasionGraph_adj_self _, connectionGraph_adj_self _⟩

end Competition

end DomainsTest.Biology.Dynamics.LotkaVolterraInvasionGraph

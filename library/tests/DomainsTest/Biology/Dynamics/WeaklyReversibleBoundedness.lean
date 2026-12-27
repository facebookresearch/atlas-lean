/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.WeaklyReversibleBoundedness
import Domains.Biology.Dynamics.DeficiencyZero.API

/-!
# Tests for bounded trajectories of every weakly reversible network with one linkage class

* The network with one species and two reactions $0 \to 0$ is weakly reversible and has one
  linkage class, while every reaction has equal source and product, the two reactions have the
  same source and product, and its species occurs in no complex. Unit rates are bounded, the
  constant map $1$ is a trajectory, and the boundedness and permanence statements apply to it.
* The network with species $A, B, C$ and reactions $A \to B$, $B \to A$, a second $A \to B$ and
  $A \to A$ is weakly reversible and has one linkage class. It has a reaction with different
  source and product, while it has a reaction with equal source and product, two reactions with
  the same source and product, and the species $C$ occurs in no complex. Unit rates are bounded,
  the constant map $(1, 2, 1)$ is a trajectory, and the boundedness and permanence statements
  apply to it.
-/

open Filter MathlibExt.Biology.Dynamics.ComplexBalanced
open Domains.Biology.Dynamics.WeaklyReversibleBoundedness

namespace DomainsTest.Biology.Dynamics.WeaklyReversibleBoundedness

-- The boundedness theorem for every network meeting the three conditions, with species and
-- reactions in `Type`.
private def BoundednessForReduced : Prop :=
  ∀ {S' : Type} {ρ' : Type} [Fintype S'] [Fintype ρ'] (N' : ReactionNetwork S' ρ'),
    (∀ s, ∃ r, N'.src r s ≠ 0 ∨ N'.prod r s ≠ 0) → (∀ r, N'.src r ≠ N'.prod r) →
    Function.Injective (fun r => (N'.src r, N'.prod r)) → N'.IsWeaklyReversible →
    N'.numLinkageClasses = 1 → ∀ {κ' : ℝ → ρ' → ℝ}, HasBoundedKinetics κ' →
    ∀ {x₀' : S' → ℝ}, (∀ s, 0 < x₀' s) → ∀ {φ' : ℝ → S' → ℝ},
    N'.IsMassActionTrajectory κ' x₀' φ' → limsup (fun t => ((‖φ' t‖ : ℝ) : EReal)) atTop < ⊤

-- The permanence corollary for every network meeting the three conditions, with species and
-- reactions in `Type`.
private def PermanenceForReduced : Prop :=
  ∀ {S' : Type} {ρ' : Type} [Fintype S'] [Fintype ρ'] (N' : ReactionNetwork S' ρ'),
    (∀ s, ∃ r, N'.src r s ≠ 0 ∨ N'.prod r s ≠ 0) → (∀ r, N'.src r ≠ N'.prod r) →
    Function.Injective (fun r => (N'.src r, N'.prod r)) → N'.IsWeaklyReversible →
    N'.numLinkageClasses = 1 → ∀ {κ' : ℝ → ρ' → ℝ}, HasBoundedKinetics κ' →
    ∀ {c₀' : S' → ℝ}, (∀ s, 0 < c₀' s) →
    (∃ δ : ℝ, 0 < δ ∧ ∀ x₀ ∈ N'.stoichiometricCompatibilityClass c₀', (∀ s, 0 < x₀ s) →
      ∀ φ, N'.IsMassActionTrajectory κ' x₀ φ → ∀ s,
        (δ : EReal) < liminf (fun t => (φ t s : EReal)) atTop) →
    ∃ ϱ : ℝ, 0 < ϱ ∧ ∀ x₀ ∈ N'.stoichiometricCompatibilityClass c₀', (∀ s, 0 < x₀ s) →
      ∀ φ, N'.IsMassActionTrajectory κ' x₀ φ → ∀ s,
        (ϱ : EReal) < liminf (fun t => (φ t s : EReal)) atTop ∧
          liminf (fun t => (φ t s : EReal)) atTop ≤ limsup (fun t => (φ t s : EReal)) atTop ∧
          limsup (fun t => (φ t s : EReal)) atTop < ((1 / ϱ : ℝ) : EReal)

private theorem unitRates_bounded {ρ : Type*} : HasBoundedKinetics fun (_ : ℝ) (_ : ρ) => (1 : ℝ) :=
  hasBoundedKinetics_iff.2 ⟨1 / 2, by norm_num, fun _ _ _ => by norm_num⟩

/-! ### Two reactions `0 → 0` -/

-- The network with one species and two reactions `0 → 0`.
private def zeroLoops : ReactionNetwork Unit (Fin 2) := ⟨0, 0⟩

private theorem zeroLoops_isWeaklyReversible : zeroLoops.IsWeaklyReversible := fun _ => .refl

private theorem zeroLoops_numLinkageClasses : zeroLoops.numLinkageClasses = 1 := by
  refine le_antisymm ?_ ReactionNetwork.numLinkageClasses_pos
  have h0 : (fun _ => 0 : Unit → ℕ) ∈ zeroLoops.complexes := ReactionNetwork.src_mem_complexes 0
  refine (ReactionNetwork.numLinkageClasses_le_card {⟨_, h0⟩} fun c => ⟨⟨_, h0⟩,
    Finset.mem_singleton_self _, ?_⟩).trans (by simp)
  obtain ⟨y, hy⟩ := c
  obtain rfl : y = fun _ => 0 := by rcases hy with ⟨r, rfl⟩ | ⟨r, rfl⟩ <;> rfl
  exact .rfl

/-- The network fails each of the three conditions: every reaction has equal source and product,
the two reactions have the same source and product, and its species occurs in no complex. -/
example : (∀ r, zeroLoops.src r = zeroLoops.prod r) ∧
    ¬Function.Injective (fun r => (zeroLoops.src r, zeroLoops.prod r)) ∧
    ¬∀ s, ∃ r, zeroLoops.src r s ≠ 0 ∨ zeroLoops.prod r s ≠ 0 :=
  ⟨fun _ => rfl, fun h => absurd (@h 0 1 rfl) (by decide), fun h => by
    obtain ⟨r, hr⟩ := h ()
    simp [zeroLoops] at hr⟩

private theorem zeroLoops_trajectory :
    zeroLoops.IsMassActionTrajectory (fun _ _ => 1) (fun _ => 1) (fun _ _ => 1) := by
  refine ReactionNetwork.isMassActionTrajectory_iff.2 ⟨rfl, fun t _ => ?_⟩
  have h : zeroLoops.massActionField ((fun _ _ => (1 : ℝ)) t) ((fun _ _ => (1 : ℝ)) t) = 0 := by
    funext s
    simp [ReactionNetwork.massActionField, zeroLoops]
  rw [h]
  exact hasDerivWithinAt_const _ _ _

/-- The boundedness statement applies to the constant trajectory $1$ of the network with two
reactions $0 \to 0$ under unit rates. -/
example (hsrc : BoundednessForReduced) :
    limsup (fun _ : ℝ => ((‖(fun _ : Unit => (1 : ℝ))‖ : ℝ) : EReal)) atTop < ⊤ :=
  limsup_norm_lt_top_of_reduced (fun N' => hsrc N') zeroLoops zeroLoops_isWeaklyReversible
    zeroLoops_numLinkageClasses unitRates_bounded (fun _ => one_pos) zeroLoops_trajectory

/-- The permanence statement applies to the network with two reactions $0 \to 0$ under unit rates,
with $c_0 = 1$. -/
example (hsrc : PermanenceForReduced)
    (hδ : ∃ δ : ℝ, 0 < δ ∧ ∀ x₀ ∈ zeroLoops.stoichiometricCompatibilityClass (fun _ => 1),
      (∀ s, 0 < x₀ s) → ∀ φ, zeroLoops.IsMassActionTrajectory (fun _ _ => 1) x₀ φ → ∀ s,
        (δ : EReal) < liminf (fun t => (φ t s : EReal)) atTop) :
    ∃ ϱ : ℝ, 0 < ϱ ∧ ∀ x₀ ∈ zeroLoops.stoichiometricCompatibilityClass (fun _ => 1),
      (∀ s, 0 < x₀ s) → ∀ φ, zeroLoops.IsMassActionTrajectory (fun _ _ => 1) x₀ φ → ∀ s,
        (ϱ : EReal) < liminf (fun t => (φ t s : EReal)) atTop ∧
          liminf (fun t => (φ t s : EReal)) atTop ≤ limsup (fun t => (φ t s : EReal)) atTop ∧
          limsup (fun t => (φ t s : EReal)) atTop < ((1 / ϱ : ℝ) : EReal) :=
  exists_lt_liminf_and_limsup_lt_of_reduced (fun N' => hsrc N') zeroLoops
    zeroLoops_isWeaklyReversible zeroLoops_numLinkageClasses unitRates_bounded (fun _ => one_pos)
    hδ

/-! ### Reactions `A → B`, `B → A`, `A → B` and `A → A` -/

-- Species `A, B, C` are `0, 1, 2`; reactions `0, 1, 2, 3` are `A → B`, `B → A`, a second `A → B`
-- and `A → A`.
private def mixedNetwork : ReactionNetwork (Fin 3) (Fin 4) :=
  ⟨![![1, 0, 0], ![0, 1, 0], ![1, 0, 0], ![1, 0, 0]],
    ![![0, 1, 0], ![1, 0, 0], ![0, 1, 0], ![1, 0, 0]]⟩

private theorem mixedNetwork_isWeaklyReversible : mixedNetwork.IsWeaklyReversible := by
  intro r
  fin_cases r
  · exact .single ⟨1, rfl, rfl⟩
  · exact .single ⟨0, rfl, rfl⟩
  · exact .single ⟨1, rfl, rfl⟩
  · exact .refl

private theorem mixedNetwork_numLinkageClasses : mixedNetwork.numLinkageClasses = 1 := by
  refine le_antisymm ?_ ReactionNetwork.numLinkageClasses_pos
  have hA := ReactionNetwork.src_mem_complexes (N := mixedNetwork) 0
  have hAB := ReactionNetwork.src_reachable_prod (N := mixedNetwork) 0
  refine (ReactionNetwork.numLinkageClasses_le_card {⟨_, hA⟩} fun c => ⟨⟨_, hA⟩,
    Finset.mem_singleton_self _, ?_⟩).trans (by simp)
  obtain ⟨y, hy⟩ := c
  rcases hy with ⟨r, rfl⟩ | ⟨r, rfl⟩ <;> fin_cases r
  all_goals first | exact .rfl | exact hAB.symm

/-- The network has a reaction with different source and product, while it has a reaction with
equal source and product, two reactions with the same source and product, and the species $C$
occurs in no complex. -/
example : mixedNetwork.src 0 ≠ mixedNetwork.prod 0 ∧ mixedNetwork.src 3 = mixedNetwork.prod 3 ∧
    ¬Function.Injective (fun r => (mixedNetwork.src r, mixedNetwork.prod r)) ∧
    ∀ r, mixedNetwork.src r 2 = 0 ∧ mixedNetwork.prod r 2 = 0 :=
  ⟨fun h => absurd (congrFun h 0) (by decide), rfl, fun h => absurd (@h 0 2 rfl) (by decide),
    fun r => by fin_cases r <;> exact ⟨rfl, rfl⟩⟩

private theorem mixedNetwork_pos : ∀ s, 0 < (![1, 2, 1] : Fin 3 → ℝ) s := by
  simp [Fin.forall_fin_succ]

private theorem mixedNetwork_trajectory :
    mixedNetwork.IsMassActionTrajectory (fun _ _ => 1) ![1, 2, 1] (fun _ => ![1, 2, 1]) := by
  refine ReactionNetwork.isMassActionTrajectory_iff.2 ⟨rfl, fun t _ => ?_⟩
  convert hasDerivWithinAt_const t (Set.Ici 0) (![1, 2, 1] : Fin 3 → ℝ) using 1
  funext s
  fin_cases s <;>
    simp [ReactionNetwork.massActionField, mixedNetwork, Fin.sum_univ_four, Fin.prod_univ_three] <;>
    norm_num

/-- The boundedness statement applies to the constant trajectory $(1, 2, 1)$ of the network with
reactions $A \to B$, $B \to A$, a second $A \to B$ and $A \to A$ under unit rates. -/
example (hsrc : BoundednessForReduced) :
    limsup (fun _ : ℝ => ((‖(![1, 2, 1] : Fin 3 → ℝ)‖ : ℝ) : EReal)) atTop < ⊤ :=
  limsup_norm_lt_top_of_reduced (fun N' => hsrc N') mixedNetwork mixedNetwork_isWeaklyReversible
    mixedNetwork_numLinkageClasses unitRates_bounded mixedNetwork_pos mixedNetwork_trajectory

/-- The permanence statement applies to the network with reactions $A \to B$, $B \to A$, a second
$A \to B$ and $A \to A$ under unit rates, with $c_0 = (1, 2, 1)$. -/
example (hsrc : PermanenceForReduced)
    (hδ : ∃ δ : ℝ, 0 < δ ∧ ∀ x₀ ∈ mixedNetwork.stoichiometricCompatibilityClass ![1, 2, 1],
      (∀ s, 0 < x₀ s) → ∀ φ, mixedNetwork.IsMassActionTrajectory (fun _ _ => 1) x₀ φ → ∀ s,
        (δ : EReal) < liminf (fun t => (φ t s : EReal)) atTop) :
    ∃ ϱ : ℝ, 0 < ϱ ∧ ∀ x₀ ∈ mixedNetwork.stoichiometricCompatibilityClass ![1, 2, 1],
      (∀ s, 0 < x₀ s) → ∀ φ, mixedNetwork.IsMassActionTrajectory (fun _ _ => 1) x₀ φ → ∀ s,
        (ϱ : EReal) < liminf (fun t => (φ t s : EReal)) atTop ∧
          liminf (fun t => (φ t s : EReal)) atTop ≤ limsup (fun t => (φ t s : EReal)) atTop ∧
          limsup (fun t => (φ t s : EReal)) atTop < ((1 / ϱ : ℝ) : EReal) :=
  exists_lt_liminf_and_limsup_lt_of_reduced (fun N' => hsrc N') mixedNetwork
    mixedNetwork_isWeaklyReversible mixedNetwork_numLinkageClasses unitRates_bounded
    mixedNetwork_pos hδ

end DomainsTest.Biology.Dynamics.WeaklyReversibleBoundedness

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Foundations.Nominal.OrbitFinite
public import CSLibExt.Logics.Modal.Kripke

/-!
# Atomic Kripke models

An atomic Kripke model has a supported set of states, a supported transition relation, and a
supported labelling relation over a vocabulary of finitely supported basic propositions. The
state set need not be invariant under the entire symmetry group.

The group can act on any atom type. The equality atoms use all permutations of a countably
infinite set, and the ordered atoms use order automorphisms of the rationals. See [Klin and Łełyk,
§§2–3 and Definition 4.4](https://arxiv.org/abs/1803.06752v3).
-/

public section

namespace Cslib.Modal.Atomic

open Cslib.Nominal
open scoped Pointwise

/-- An atomic Kripke model over atoms `A` and a symmetry group `G` acting on them.
The state set, transition relation and valuation share a finite support, and each state and
proposition has finite support. The ambient Kripke carrier is nonempty; the actual state set
may be empty. Equality atoms use permutations of a countably infinite set, and ordered atoms
use order automorphisms of the rationals (Klin and Łełyk, Definition 4.4). -/
structure AtomicKripkeModel (G A X P : Type*) [Group G] [MulAction G A]
    [MulAction G X] [MulAction G P] extends Cslib.Modal.KripkeModel X P where
  /-- The actual states, a possibly empty and non-equivariant subset of the ambient carrier. -/
  states : Set X
  /-- Every transition stays in the state set. -/
  rel_states : ∀ {x y}, rel x y → x ∈ states ∧ y ∈ states
  /-- Propositions are true only at states. -/
  valuation_state : ∀ {x p}, valuation x p → x ∈ states
  /-- Each individual state has finite support. -/
  state_finite_support : ∀ x ∈ states, ∃ S : Finset A, MulAction.Supports G (S : Set A) x
  /-- Each proposition in the equivariant vocabulary has finite support. -/
  proposition_finite_support : ∀ p : P, ∃ S : Finset A, MulAction.Supports G (S : Set A) p
  /-- One common finite support for the state set and the two relations. -/
  supported : ∃ S : Finset A, MulAction.Supports G (S : Set A) states ∧
    SupportsRelation G S rel ∧ SupportsRelation G S valuation

namespace AtomicKripkeModel

variable {G A X P : Type*} [Group G] [MulAction G A] [MulAction G X] [MulAction G P]

/-- An atomic Kripke model is orbit-finite when its set of states is orbit-finite. -/
@[expose] def IsOrbitFinite (M : AtomicKripkeModel G A X P) : Prop := OrbitFinite G A M.states

/-- A model is deterministic if each state has exactly one successor in the state set. -/
@[expose] def IsDeterministic (M : AtomicKripkeModel G A X P) : Prop :=
  ∀ x ∈ M.states, ∃! y, y ∈ M.states ∧ M.rel x y

/-- Restrict the ambient Kripke model to its actual states when that set is nonempty. -/
def restrict (M : AtomicKripkeModel G A X P) (h : M.states.Nonempty) :
    KripkeModel M.states P where
  nonempty_world := by
    obtain ⟨x, hx⟩ := h
    exact ⟨⟨x, hx⟩⟩
  rel x y := M.rel x.val y.val
  valuation x p := M.valuation x.val p

/-- The restricted model has exactly the original edges on actual states. -/
theorem restrict_rel (M : AtomicKripkeModel G A X P) (h : M.states.Nonempty)
    (x y : M.states) : (M.restrict h).rel x y ↔ M.rel x.val y.val := by
  simp only [restrict]

/-- Truth of a Kripke atom in the restricted model is the original valuation. -/
theorem restrict_atom (M : AtomicKripkeModel G A X P) (h : M.states.Nonempty)
    (x : M.states) (p : P) : (M.restrict h).Satisfies x (.atom p) ↔ M.valuation x.val p := by
  rw [KripkeModel.satisfies_atom]
  simp only [restrict]

variable (A) in
/-- An ordinary Kripke model is an atomic one when the state and proposition actions are trivial. -/
def ofClassical (M : KripkeModel X P) (hx : ∀ (g : G) (x : X), g • x = x)
    (hp : ∀ (g : G) (p : P), g • p = p) : AtomicKripkeModel G A X P where
  toKripkeModel := M
  states := Set.univ
  rel_states := fun _ => ⟨Set.mem_univ _, Set.mem_univ _⟩
  valuation_state := fun _ => Set.mem_univ _
  state_finite_support := fun x _ => ⟨∅, fun g _ => hx g x⟩
  proposition_finite_support := fun p => ⟨∅, fun g _ => hp g p⟩
  supported := by
    refine ⟨∅, set_support_iff.mpr (fun _ _ => ⟨fun _ => Set.mem_univ _, fun _ => Set.mem_univ _⟩),
      supportsRelation_iff.mpr ?_, supportsRelation_iff.mpr ?_⟩
    · intro g x y
      change M.rel ((g : G) • x) ((g : G) • y) ↔ M.rel x y
      rw [hx g x, hx g y]
    · intro g x p
      change M.valuation ((g : G) • x) ((g : G) • p) ↔ M.valuation x p
      rw [hx g x, hp g p]

variable (A) in
/-- The classical lift has every ambient world as an actual state. -/
@[simp] theorem ofClassical_states (M : KripkeModel X P) (hx : ∀ (g : G) (x : X), g • x = x)
    (hp : ∀ (g : G) (p : P), g • p = p) : (ofClassical A M hx hp).states = Set.univ := by
  simp only [ofClassical]

variable (A) in
/-- Forgetting the nominal data of the classical lift recovers the original Kripke model. -/
@[simp] theorem ofClassical_toKripkeModel (M : KripkeModel X P)
    (hx : ∀ (g : G) (x : X), g • x = x) (hp : ∀ (g : G) (p : P), g • p = p) :
    (ofClassical A M hx hp).toKripkeModel = M := by
  simp only [ofClassical]

variable (A) in
/-- A classical model lifted with trivial actions is orbit-finite exactly when its world type
is finite. -/
theorem ofClassical_orbitFinite_iff (M : KripkeModel X P) (hx : ∀ (g : G) (x : X), g • x = x)
    (hp : ∀ (g : G) (p : P), g • p = p) :
    (ofClassical A M hx hp).IsOrbitFinite ↔ Finite X := by
  simp only [IsOrbitFinite, ofClassical_states, orbitFinite_iff_finite_of_trivial hx,
    Set.finite_univ_iff]

end AtomicKripkeModel
end Cslib.Modal.Atomic

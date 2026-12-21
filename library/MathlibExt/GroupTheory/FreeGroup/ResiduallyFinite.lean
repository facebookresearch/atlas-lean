/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.ResiduallyFinite

import Mathlib.Logic.Equiv.Fintype

/-!
# Residual finiteness of free groups

A nonidentity word survives in a finite permutation group. Extend left multiplication by
each generator, wherever it stays among the suffix values of the word, to a permutation.

The proof is adapted from the formalization of Puder and Parzanchevski's
*Measure Preserving Words are Primitive* (arXiv:1202.3269),
`FormalizedPapers/GroupTheory/PuderParzanchevski2014/FixedPoints/FreeGroups.lean`.
-/

namespace FreeGroup

universe u

namespace FiniteTrace

variable {X V : Type*} [MulAction (FreeGroup X) V]

open Classical in
/- The states of the signed walk. For a left action the rightmost letter acts first. -/
public noncomputable def states (v : V) : List (X × Bool) → Finset V
  | [] => {v}
  | x :: w => insert (FreeGroup.mk (x :: w) • v) (states v w)

@[simp] public theorem states_nil (v : V) : states (X := X) v [] = {v} := by rfl

open Classical in
public theorem states_cons (v : V) (x : X × Bool) (w : List (X × Bool)) :
    states v (x :: w) = insert (FreeGroup.mk (x :: w) • v) (states v w) := by rfl

private theorem last_mem (v : V) (w : List (X × Bool)) : FreeGroup.mk w • v ∈ states v w := by
  cases w <;> simp [states, ← FreeGroup.one_eq_mk]

public theorem first_mem (v : V) (w : List (X × Bool)) : v ∈ states v w := by
  classical
  induction w with
  | nil => simp
  | cons l w ih => exact Finset.mem_insert_of_mem ih

/-- **A retained signed Schreier walk has the same endpoint in every compatible completion.**
Let a free group act on a set, and retain finitely many vertices. On those vertices choose
permutations agreeing with every old positive generator transition whose two ends were
retained. If every suffix state of a signed word from a retained starting vertex is retained,
evaluating the completed permutations gives the original endpoint. Checking only positive
transitions suffices for traversing edges backwards too.

Source: Derived for the graph completion posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.A, Exercise 10, p. 87. -/
public theorem read (D : Finset V) (σ : X → Equiv.Perm D)
    (hσ : ∀ (l : X) (v : D) (h : of l • v.val ∈ D), σ l v = ⟨of l • v.val, h⟩)
    (v : D) (w : List (X × Bool)) (hw : states v.val w ⊆ D) :
    (lift σ (FreeGroup.mk w) v).val = FreeGroup.mk w • v.val := by
  classical
  induction w with
  | nil => simp [← FreeGroup.one_eq_mk]
  | cons l w ih =>
    have ha := ih (fun z hz ↦ hw (Finset.mem_insert_of_mem hz))
    have hm := hw (last_mem v.val (l :: w))
    let a := lift σ (FreeGroup.mk w) v
    change a.val = FreeGroup.mk w • v.val at ha
    rcases l with ⟨l, s⟩; cases s with
    | true =>
      have prod : FreeGroup.mk ((l, true) :: w) = of l * FreeGroup.mk w := rfl
      have hh : of l • a.val ∈ D := by rwa [ha, ← mul_smul, ← prod]
      rw [prod, _root_.map_mul, lift_apply_of, Equiv.Perm.mul_apply, mul_smul]
      exact (congrArg Subtype.val (hσ l a hh)).trans (congrArg (of l • ·) ha)
    | false =>
      have prod : FreeGroup.mk ((l, false) :: w) = (of l)⁻¹ * FreeGroup.mk w := rfl
      let b : D := ⟨FreeGroup.mk ((l, false) :: w) • v.val, hm⟩
      have hb : of l • b.val = a.val := by
        change of l • (FreeGroup.mk ((l, false) :: w) • v.val) = _
        rw [ha, prod, mul_smul, smul_inv_smul]
      have hh : of l • b.val ∈ D := hb ▸ a.property
      have he : σ l b = a := (hσ l b hh).trans (Subtype.ext hb)
      rw [prod, _root_.map_mul, _root_.map_inv, lift_apply_of, Equiv.Perm.mul_apply]
      exact congrArg Subtype.val ((Equiv.symm_apply_eq _).mpr he.symm)

/-- **A finite set of Schreier vertices supports permutations retaining all internal edges.**
Restrict a free-group action to finitely many vertices. For each label keep all transitions
whose two ends belong to that set. There are permutations of exactly those vertices that
realize every kept transition; the vertex set does not have to be invariant.

Source: For finite connected subgraphs of finite rose covers, completion is posed as an
exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.A, Exercise 10, p. 87. The version for induced subgraphs on arbitrary finite
vertex sets and arbitrary generator types is derived here. -/
public theorem complete (S : Finset V) :
    ∃ σ : X → Equiv.Perm S,
      ∀ (x : X) (g : S) (hg : FreeGroup.of x • (g : V) ∈ S),
        σ x g = ⟨FreeGroup.of x • (g : V), hg⟩ := by
  have h (x : X) : ∃ σ : Equiv.Perm S,
      ∀ g : {g : S // FreeGroup.of x • (g : V) ∈ S},
        σ g.val = ⟨FreeGroup.of x • (g.val : V), g.property⟩ := by
    apply Equiv.Perm.exists_extending_pair
    · exact Subtype.val_injective
    · intro a b h
      apply Subtype.ext
      apply Subtype.ext
      exact MulAction.injective (FreeGroup.of x) (congrArg Subtype.val h)
  choose σ hσ using h
  exact ⟨σ, fun x g hg => hσ x ⟨g, hg⟩⟩

end FiniteTrace

private theorem exists_finite_monoidHom_apply_ne_one {X : Type u} (g : FreeGroup X) (hg : g ≠ 1) :
    ∃ (K : Type u) (_ : Group K) (_ : Finite K) (f : FreeGroup X →* K), f g ≠ 1 := by
  obtain ⟨w, rfl⟩ := Quot.exists_rep g
  let S := FiniteTrace.states (1 : FreeGroup X) w
  obtain ⟨σ, hσ⟩ := FiniteTrace.complete (X := X) S
  refine ⟨Equiv.Perm S, inferInstance, inferInstance, FreeGroup.lift σ, ?_⟩
  intro hf
  change FreeGroup.lift σ (FreeGroup.mk w) = 1 at hf
  have he := FiniteTrace.read S σ hσ ⟨1, FiniteTrace.first_mem _ w⟩ w (fun _ h => h)
  rw [hf] at he
  exact hg (by simpa [smul_eq_mul] using he.symm)

/-- A free group on any type of generators is residually finite. -/
public instance instResiduallyFinite (X : Type u) : Group.ResiduallyFinite (FreeGroup X) :=
  Group.residuallyFinite_of_forall_exists_finite_monoidHom
    exists_finite_monoidHom_apply_ne_one

end FreeGroup

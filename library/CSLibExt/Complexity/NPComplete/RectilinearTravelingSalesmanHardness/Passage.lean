/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearTravelingSalesmanHardness.Extension
public import CSLibExt.Complexity.NPComplete.RectilinearTravelingSalesmanHardness.Pieces

/-!
# Passages through a constraint

Each slot labels an even spoke, a connection through the constraint, and an
odd spoke. The even spoke is traversed outward, the connection in its given
order and the odd spoke inward. A wheel chooses the next even spoke. Following
three steps from an odd spoke therefore gives the return to the odd spokes.
-/

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearTravelingSalesman

open Equiv Equiv.Perm Cslib.Complexity.PermutationConsensus.ClosestSearch BitstringEncoding

namespace Passage

variable {S : Type*}

/-- A slot with a choice of either its constraint connection (`none`) or its
signal spoke (`some` of the lane parity). -/
public abbrev Part (S : Type*) := S × Option Bool

/-- Allowed directed joins of parts for a constraint permutation `c` and wheel
permutation `w`. -/
@[expose] public def Step (c w : Perm S) : Part S → Part S → Prop
  | (i, some true), (j, some false) => j = i ∨ j = w i
  | (i, some false), (j, none) => j = i
  | (i, none), (j, some true) => j = c i
  | _, _ => False

private def follow (c : Perm S) : Perm (Part S) where
  toFun
    | (i, some true) => (i, some false)
    | (i, some false) => (i, none)
    | (i, none) => (c i, some true)
  invFun
    | (i, some false) => (i, some true)
    | (i, some true) => (c.symm i, none)
    | (i, none) => (i, some false)
  left_inv := by rintro ⟨i, _ | (_ | _)⟩ <;> simp
  right_inv := by rintro ⟨i, _ | (_ | _)⟩ <;> simp

private def mark : S ↪ Part S := ⟨fun i => (i, some true), fun _ _ h => congrArg Prod.fst h⟩

private theorem step_iff (c w : Perm S) (i j : Part S) :
    Step c w i j ↔ j = follow c i ∨ j = follow c (w.viaEmbedding mark i) := by
  obtain ⟨x, b⟩ := i
  by_cases hb : b = some true
  · subst b
    rw [show (x, some true) = mark x from rfl, viaEmbedding_apply]
    change Step c w (x, some true) j ↔ j = (x, some false) ∨ j = (w x, some false)
    obtain ⟨y, _ | (_ | _)⟩ := j <;> simp [Step]
  · rw [viaEmbedding_apply_of_notMem _ _ _ (by rintro ⟨_, h⟩; exact hb (congrArg Prod.snd h.symm))]
    obtain ⟨y, _ | (_ | _)⟩ := j <;> rcases b with _ | (_ | _) <;> simp_all [Step, follow]

private theorem compressed [Finite S] (c w : Perm S) :
    (∃ a : Perm (Part S), (∀ i, a i = i ∨ a i = w.viaEmbedding mark i) ∧
      (a * follow c).IsCycleOn Set.univ) ↔
    ∃ a : Perm S, (∀ i, a i = i ∨ a i = w i) ∧ (a * c).IsCycleOn Set.univ := by
  apply matching_iff_return
  · intro i
    refine ⟨3, by decide, rfl, fun n hn hk => ?_⟩
    have : n = 1 ∨ n = 2 := by omega
    rcases this with rfl | rfl
    · change (i, some false) ∉ Set.range mark
      rintro ⟨_, h⟩
      cases h
    · change (i, none) ∉ Set.range mark
      rintro ⟨_, h⟩
      cases h
  · rintro ⟨i, _ | (_ | _)⟩
    · exact ⟨c i, 1, rfl⟩
    · exact ⟨c i, 2, rfl⟩
    · exact ⟨i, .rfl⟩

variable {A : Type*} [Fintype A] [Nonempty A] [DecidableEq A]

/-- For a nonempty finite network of unary, binary and ternary constraints,
suppose the arm permutations `g` and `s` generate a connected relation and
each signal meets at most one arm in total among all nonbinary constraints.
Two arms of the same constraint count separately. If a layout realizes
the prescribed steps, any enumeration covering the placed points of the
given total size encodes a yes-instance exactly when there is an exact-one
assignment. The proof uses `assignment_of_cycle` and `matching_of_assignment`. -/
public theorem tour_iff_assignment (g s : Perm A)
    (hg : ∀ i, g (g i) = i ∨ g (g (g i)) = i)
    (hc : ∀ r : Setoid A, (∀ i, r i (g i)) → (∀ i, r i (s i)) → ∀ i j, r i j)
    (ha : ∀ i j, s.SameCycle i j →
      ¬ (g (g i) = i ∧ g i ≠ i) → ¬ (g (g j) = j ∧ g j ≠ j) → i = j)
    (p : Part (A × Fin 5) → Piece) (hp : Piece.Layout p (Step (gate g) (wheels s)))
    (l : List Diamond) (hl : l.length = ∑ i, (p i).size)
    (hm : ∀ i, ∀ x ∈ (p i).path.points, place (p i).cell (p i).rot x ∈ l) :
    rectilinearTravelingSalesmanDec (bitEncode (cloud l)) = true ↔ ∃ b, Assignment g s b := by
  rw [hp.cloud_iff _ _ (step_iff _ _) l hl hm, compressed]
  exact ⟨fun ⟨_, h, he⟩ => ⟨_, assignment_of_cycle hg h he⟩,
    fun ⟨_, hb⟩ => matching_of_assignment hb hc ha⟩

end Passage

end MetaMathlibExt.Complexity.NPComplete.RectilinearTravelingSalesman

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.JuschenkoMonod.EvenTower
public import MathlibExt.GroupTheory.JuschenkoMonod.DisplacedSupports
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.Tactic.FinCases

/-! # A normal subgroup on an eight-level tower

If five levels of a clopen tower lie in a set displaced by a normal-subgroup element,
two overlapping three-cycles there have a commutator in the normal subgroup. Its preimage
in the simple alternating group on eight letters is consequently the whole group.
-/

public section

namespace MathlibExt.GroupTheory.JuschenkoMonod

open Set Equiv
open scoped commutatorElement

variable {X : Type*} [TopologicalSpace X] (T : X ≃ₜ X)

/-- The alternating full group acts faithfully by its defining permutations of points. -/
@[expose] def alternatingAction : alternatingFullGroup T →* Equiv.Perm X where
  toFun g := g.val.val.toEquiv
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Two alternating-full-group elements inducing the same permutation are equal. -/
theorem alternatingAction_injective : Function.Injective (alternatingAction T) :=
  fun _ _ h => Subtype.ext (Subtype.ext (Homeomorph.toEquiv_injective h))

private def leftLocal : alternatingGroup (Fin 8) :=
  ⟨cycleThree 3 4 5, by simp [alternatingGroup, cycleThree]⟩

private def rightLocal : alternatingGroup (Fin 8) :=
  ⟨cycleThree 5 6 7, by simp [alternatingGroup, cycleThree]⟩

private theorem local_noncommuting : ⁅leftLocal, rightLocal⁆ ≠ 1 := by
  intro he
  have h := commutatorElement_eq_one_iff_mul_comm.mp he
  have bad := congrArg (fun f : alternatingGroup (Fin 8) => f.val 5) h
  exact (by decide : leftLocal.val (rightLocal.val 5) ≠ rightLocal.val (leftLocal.val 5)) bad

/-- Suppose `h` in a normal subgroup displaces `W`, and the last five levels of an
eight-level tower lie in `W`. Every even permutation of that tower lies in the normal subgroup. -/
theorem ClopenTower.even_mem_of_displaced {T : X ≃ₜ X} (t : ClopenTower T (Fin 8))
    (N : Subgroup (alternatingFullGroup T)) [N.Normal] {h : alternatingFullGroup T} (hh : h ∈ N)
    {W : Set X} (hd : Disjoint W (h.val.val '' W)) (inside : ∀ i : Fin 8, 3 ≤ i.val → t.level i ⊆ W)
    (σ : alternatingGroup (Fin 8)) : t.altHom σ ∈ N := by
  let H := N.comap t.altHom
  let simple : IsSimpleGroup (alternatingGroup (Fin 8)) := alternatingGroup.isSimpleGroup (by simp)
  have fix (f : alternatingGroup (Fin 8)) (hf : ∀ i : Fin 8, i.val < 3 → f.val i = i) :
      ∀ x ∉ W, alternatingAction T (t.altHom f) x = x := by
    intro x hx
    change (t.altHom f).val.val x = x
    rw [t.altHom_val]
    by_cases hx' : x ∈ ⋃ i, t.level i
    · obtain ⟨i, u, hu, rfl⟩ := mem_iUnion.mp hx'
      have hi : i.val < 3 := lt_of_not_ge fun h => hx (inside i h (mem_image_of_mem _ hu))
      rw [t.permHom_level f.val i hu, hf i hi]
    · exact t.permHom_outside f.val hx'
  have hcomm : ⁅leftLocal, rightLocal⁆ ∈ H := by
    change t.altHom ⁅leftLocal, rightLocal⁆ ∈ N
    rw [map_commutatorElement]
    exact commutator_mem_of_displaced (alternatingAction T) (alternatingAction_injective T) N hh hd
      (fix leftLocal (by decide)) (fix rightLocal (by decide))
  rcases Subgroup.Normal.eq_bot_or_eq_top H with he | he
  · exact (local_noncommuting (Subgroup.mem_bot.mp (he ▸ hcomm))).elim
  · change σ ∈ H
    rw [he]
    exact Subgroup.mem_top _

end MathlibExt.GroupTheory.JuschenkoMonod

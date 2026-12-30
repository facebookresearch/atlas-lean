/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.NormalEleven

/-!
# The action on the normal eleven-subgroup and passage to quotients
-/

@[expose] public section

namespace HeinekenWitness.Key

open Subgroup hiding commutator

/-- A normal eleven-subgroup `S` with five-group quotient. Modulo `S` and a subgroup
centralizing `S`, the quotient is abelian of exponent dividing five. -/
def SplitAction (G : Type*) [Group G] : Prop :=
  ∃ (S C : Subgroup G) (_hS : S.Normal), IsPGroup 11 S ∧ IsPGroup 5 (G ⧸ S) ∧
    C ≤ centralizer (S : Set G) ∧ R G ≤ S ⊔ C ∧ ∀ x : G, x ^ 5 ∈ S ⊔ C

/-- The split-action conditions descend to every surjective image. -/
theorem splitAction_image {G L : Type*} [Group G] [Group L] (f : G →* L)
    (hf : Function.Surjective f) (h : SplitAction G) : SplitAction L := by
  obtain ⟨S, C, hn, hp, hq, hc, hr, he⟩ := h
  have hn' := hn.map f hf
  let m := QuotientGroup.map S (S.map f) f (le_comap_map _ _)
  have hm : Function.Surjective m := QuotientGroup.map_surjective_of_surjective S (S.map f) f
    ((QuotientGroup.mk'_surjective _).comp hf) _
  refine ⟨S.map f, C.map f, hn', hp.map f, hq.of_surjective m hm, ?_, ?_, ?_⟩
  · rintro _ ⟨c, hc', rfl⟩
    apply mem_centralizer_iff.mpr
    rintro _ ⟨s, hs, rfl⟩
    simpa only [map_mul] using congrArg f (mem_centralizer_iff.mp (hc hc') s hs)
  · change _root_.commutator L ≤ _
    rw [← map_commutator_of_surjective hf, ← Subgroup.map_sup]
    exact map_mono hr
  · intro x; obtain ⟨y, rfl⟩ := hf x
    rw [← map_pow, ← Subgroup.map_sup]
    exact mem_map_of_mem _ (he y)

/-- A key group satisfies the split-action conditions with its derived eleven-subgroup. -/
theorem member_splitAction {T : Type*} [Group T] (h : Member T) : SplitAction T := by
  refine ⟨R T, ⊥, inferInstance, h.derived, ?_, bot_le, le_sup_left,
    fun x => (show R T ≤ R T ⊔ ⊥ from le_sup_left) (h.fifth x)⟩
  · intro x
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (R T) x
    refine ⟨1, ?_⟩
    rw [pow_one, ← map_pow]; exact (QuotientGroup.eq_one_iff _).mpr (h.fifth y)

end HeinekenWitness.Key

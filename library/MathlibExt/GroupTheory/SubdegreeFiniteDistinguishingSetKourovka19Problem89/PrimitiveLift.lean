/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SubdegreeFiniteDistinguishingSetKourovka19Problem89.Base
public import Mathlib.GroupTheory.GroupAction.SubMulAction.OfStabilizer
import MathlibExt.GroupTheory.SubdegreeFiniteDistinguishingSetKourovka19Problem89.SimpleFactor
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-!
# From witnesses to regular subsets in primitive actions

For a finite group acting on a finite set, consider a map to a perfect simple
group that kills the action kernel and surjects on every subset stabilizer.
We obtain such a map from a finite preprimitive permutation group. Under the
primitive bound this bounds the orders of finite perfect simple members of
a class with witnesses.
-/

namespace DistinguishingSet

open MulAction
open scoped Pointwise

variable {G X S : Type} [Group G] [MulAction G X] [Group S]

/-- In a transitive action on a nontrivial finite set there is a nonempty proper
block whose translates carry a primitive action. The setwise stabilizer acts
transitively on the block, and the equivariant projection sends each point to
the unique translate containing it. -/
public theorem primitive_blocks (G X : Type) [Group G] [MulAction G X] [Finite X]
    [Nontrivial X] [IsPretransitive G X] :
    ∃ B : Set X, B.Nonempty ∧ B ≠ Set.univ ∧ IsBlock G B ∧
      IsPretransitive (stabilizer G B) B ∧ IsPreprimitive G (orbit G B) ∧
      ∃ f : X →[G] orbit G B, Function.Surjective f ∧
        ∀ x b, f x = b ↔ x ∈ b.val := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  let U := {B : Set X | x ∈ B ∧ B ≠ Set.univ ∧ IsBlock G B}
  have hu : U.Nonempty := by
    refine ⟨{x}, rfl, fun e => hxy.symm ?_, IsBlock.singleton⟩
    exact Set.mem_singleton_iff.mp (show y ∈ ({x} : Set X) by rw [e]; trivial)
  obtain ⟨B, ⟨hx, hp, hB⟩, hmax⟩ := U.toFinite.exists_maximal hu
  have hne : B.Nonempty := ⟨x, hx⟩
  have ht : IsPretransitive (stabilizer G B) B := by
    constructor
    intro a b
    obtain ⟨g, hg⟩ := exists_smul_eq G a.val b.val
    exact ⟨⟨g, hB.smul_eq_of_mem a.property (hg.symm ▸ b.property)⟩, Subtype.ext hg⟩
  have hpart := (hB.isBlockSystem hne).1.2
  choose p hmem huniq using hpart
  let q (z : X) : orbit G B := ⟨p z, (hmem z).1⟩
  have hq (z : X) (b : orbit G B) : q z = b ↔ z ∈ b.val := by
    refine ⟨fun e => e ▸ (show z ∈ (q z).val from (hmem z).2), fun hz => ?_⟩
    exact Subtype.ext (huniq z b.val ⟨b.property, hz⟩).symm
  let f : X →[G] orbit G B :=
    ⟨q, fun g z => (hq _ _).mpr (Set.smul_mem_smul_set (hmem z).2)⟩
  have hf : Function.Surjective f := by
    rintro ⟨_, g, rfl⟩
    exact ⟨g • x, (hq _ _).mpr (Set.smul_mem_smul_set hx)⟩
  refine ⟨B, hne, hp, hB, ht, ?_, f, hf, hq⟩
  let b : orbit G B := ⟨B, mem_orbit_self B⟩
  apply IsPreprimitive.of_isTrivialBlock_base b
  intro A ha hA
  have hsub : B ⊆ f ⁻¹' A := fun z hz => show q z ∈ A by rwa [(hq z b).mpr hz]
  by_cases e : f ⁻¹' A = Set.univ
  · right
    exact Set.eq_univ_of_forall fun a => by
      obtain ⟨z, rfl⟩ := hf a
      exact show z ∈ f ⁻¹' A by rw [e]; trivial
  · have hle : f ⁻¹' A ⊆ B := hmax ⟨hsub hx, e, hA.preimage f⟩ hsub
    have he (a : orbit G B) (ha' : a ∈ A) : a = b := by
      obtain ⟨z, rfl⟩ := hf a
      exact (hq z b).mpr (hle ha')
    exact Or.inl fun a ha' c hc => (he a ha').trans (he c hc).symm

private structure Invisible (X : Type) [MulAction G X] (π : G →* S) : Prop where
  kernel : ∀ g : G, (∀ x : X, g • x = x) → π g = 1
  lifts : ∀ U : Set X, ∀ t : S, ∃ g : G, g • U = U ∧ π g = t

variable {π : G →* S}

private theorem Invisible.surjective (h : Invisible X π) : Function.Surjective π := by
  intro t
  obtain ⟨g, _, hg⟩ := h.lifts ∅ t
  exact ⟨g, hg⟩

private theorem Invisible.block (h : Invisible X π) {B : Set X} (hB : IsBlock G B)
    (hk : fixingSubgroup G B ≤ π.ker) :
    Invisible B (π.comp (stabilizer G B).subtype) where
  kernel g hg := hk ((mem_fixingSubgroup_iff G).mpr fun x hx =>
    congrArg Subtype.val (hg ⟨x, hx⟩))
  lifts U t := by
    rcases U.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · obtain ⟨g, he, ht⟩ := h.lifts B t
      exact ⟨⟨g, he⟩, Set.smul_set_empty, ht⟩
    obtain ⟨g, he, ht⟩ := h.lifts (Subtype.val '' U) t
    have hm : g • x.val ∈ Subtype.val '' U := by
      rw [← he]
      exact Set.smul_mem_smul_set (Set.mem_image_of_mem _ hx)
    have hg : g ∈ stabilizer G B :=
      hB.smul_eq_of_mem x.property (Set.image_subset_range _ _ hm |>.elim fun y hy =>
        hy ▸ y.property)
    refine ⟨⟨g, hg⟩, Set.image_injective.mpr Subtype.val_injective ?_, ht⟩
    change Subtype.val '' ((fun z : B => (⟨g, hg⟩ : stabilizer G B) • z) '' U) = _
    rw [Set.image_image]
    change ((fun z : B => g • z.val) '' U) = _
    rw [← Set.image_image (fun z : X => g • z)]
    exact he

private theorem Invisible.primitive [Finite G] [Finite X] [IsSimpleGroup S]
    (hs : commutator S = ⊤) (h : Invisible X π) :
    ∃ (Y : Type) (_ : Finite Y) (H : Type) (_ : Group H) (_ : MulAction H Y)
      (_ : IsPreprimitive H Y) (ρ : H →* S), Invisible Y ρ := by
  induction hn : Nat.card X using Nat.strong_induction_on generalizing G X with
  | ind n ih =>
    by_cases ht : IsPretransitive G X
    · cases subsingleton_or_nontrivial X with
      | inl hX => exact ⟨X, inferInstance, G, inferInstance, inferInstance,
          IsPreprimitive.of_subsingleton, π, h⟩
      | inr hX =>
        obtain ⟨B, hne, hp, hB, _, hprim, f, hf, hf'⟩ := primitive_blocks G X
        let N := (toPermHom G (orbit G B)).ker
        have : (N.map π).Normal := Subgroup.Normal.map inferInstance π h.surjective
        rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (N.map π) with h0 | h1
        · refine ⟨orbit G B, inferInstance, G, inferInstance, inferInstance, hprim, π, ?_⟩
          constructor
          · exact fun g hg => (N.map_eq_bot_iff.mp h0)
              (MonoidHom.mem_ker.mpr (Equiv.ext hg))
          · intro U t
            obtain ⟨g, he, ht'⟩ := h.lifts (f ⁻¹' U) t
            refine ⟨g, ?_, ht'⟩
            have he' := congrArg (Set.image f) he
            rwa [image_smul_set, Set.image_preimage_eq U hf] at he'
        · obtain ⟨⟨_, g, rfl⟩, hk⟩ := exists_fixingSubgroup_le_ker π hs h.kernel N h1
            (fun b : orbit G B => b.val) (fun x => ⟨f x, (hf' x _).mp rfl⟩) (by
              intro n b
              exact congrArg Subtype.val
                (Equiv.congr_fun (MonoidHom.mem_ker.mp n.property) b))
          have hlt : Nat.card ↥(g • B) < n := by
            have hp' : g • B ≠ (Set.univ : Set X) := by
              intro e
              apply hp
              rw [← inv_smul_smul g B, e, Set.smul_set_univ]
            rw [← hn, Nat.card_coe_set_eq, ← Set.ncard_univ]
            exact Set.ncard_lt_ncard (Set.ssubset_univ_iff.mpr hp')
          exact ih _ hlt (h.block (hB.translate g) hk) rfl
    · obtain ⟨x, hk⟩ := exists_fixingSubgroup_le_ker π hs h.kernel ⊤
        (by rw [Subgroup.map_top, MonoidHom.range_eq_top.mpr h.surjective])
        (orbit G (α := X)) (fun x => ⟨x, mem_orbit_self x⟩) (fun n y => smul_orbit n.val y)
      have hp : orbit G x ≠ Set.univ := fun e => ht
        ((isPretransitive_iff_base x).mpr fun y => show y ∈ orbit G x by rw [e]; trivial)
      have hlt : Nat.card (orbit G x) < n := by
        rw [← hn, Nat.card_coe_set_eq, ← Set.ncard_univ]
        exact Set.ncard_lt_ncard (Set.ssubset_univ_iff.mpr hp)
      exact ih _ hlt (h.block (IsBlock.orbit x) hk) rfl

/-- The permutation image of a preprimitive action is preprimitive by
`MulAction.IsPreprimitive.of_surjective` applied to the identity map. -/
private theorem image_primitive [IsPreprimitive G X] :
    IsPreprimitive (toPermHom G X).range X := by
  let f : X →ₑ[(toPermHom G X).rangeRestrict] X := ⟨id, fun _ _ => rfl⟩
  exact IsPreprimitive.of_surjective (f := f) Function.surjective_id

private theorem Invisible.image (h : Invisible X π) :
    ∃ ρ : (toPermHom G X).range →* S, Invisible X ρ := by
  let f := (toPermHom G X).rangeRestrict
  have hker : f.ker ≤ π.ker := by
    rw [MonoidHom.ker_rangeRestrict]
    exact fun g hg => h.kernel g (Equiv.congr_fun (MonoidHom.mem_ker.mp hg))
  obtain ⟨s, hs⟩ := (toPermHom G X).rangeRestrict_surjective.hasRightInverse
  refine ⟨f.liftOfRightInverse s hs ⟨π, hker⟩, ?_, ?_⟩
  · intro g hg
    have he : g = 1 := Subtype.ext (Equiv.ext hg)
    rw [he, map_one]
  · intro U t
    obtain ⟨g, hg, ht⟩ := h.lifts U t
    exact ⟨f g, hg, (MonoidHom.liftOfRightInverse_comp_apply f s hs ⟨π, hker⟩ g).trans ht⟩

-- Even when the alternating subgroup maps isomorphically onto the quotient,
-- the singleton stabilizer is too small to surject.
private theorem Invisible.not_alternating [Fintype X] [DecidableEq X]
    {P : Subgroup (Equiv.Perm X)} [IsPretransitive P X] {ρ : P →* S}
    (h : Invisible X ρ) (hs : commutator S = ⊤) [Nontrivial S] (hn : 5 ≤ Nat.card X)
    (ha : alternatingGroup X ≤ P) : False := by
  have : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have : IsSimpleGroup (alternatingGroup X) := alternatingGroup.isSimpleGroup hn
  let φ := ρ.comp (Subgroup.inclusion ha)
  rcases Subgroup.Normal.eq_bot_or_eq_top φ.ker with hinj | htriv
  · let x : X := Classical.arbitrary X
    have honto : Function.Surjective (ρ.comp (stabilizer P x).subtype) := by
      intro t
      obtain ⟨g, he, ht⟩ := h.lifts {x} t
      rw [Set.smul_set_singleton, Set.singleton_eq_singleton_iff] at he
      exact ⟨⟨g, he⟩, ht⟩
    have : Finite S := Finite.of_surjective _ h.surjective
    have hle := (Nat.card_le_card_of_injective φ (φ.ker_eq_bot_iff.mp hinj)).trans
      (Nat.card_le_card_of_surjective _ honto)
    have hlt := Nat.mul_lt_mul_of_pos_right (show 2 < Nat.card X by omega)
      (Nat.card_pos (α := stabilizer P x))
    rw [← index_stabilizer_of_transitive P x, Subgroup.index_mul_card] at hlt
    exact (hlt.trans_le P.card_le_card_group).not_ge
      ((two_mul_nat_card_alternatingGroup (α := X)).symm.le.trans (Nat.mul_le_mul_left 2 hle))
  · have hle : commutator P ≤ ρ.ker := by
      intro g hg
      have hm : g.val ∈ alternatingGroup X := by
        apply alternatingGroup.commutator_perm_le
        have hm : g.val ∈ (commutator P).map P.subtype := ⟨g, hg, rfl⟩
        rw [Subgroup.map_subtype_commutator] at hm
        exact Subgroup.commutator_mono le_top le_top hm
      exact show (⟨g.val, hm⟩ : alternatingGroup X) ∈ φ.ker by rw [htriv]; trivial
    have hb := (commutator P).map_eq_bot_iff.mpr hle
    rw [map_commutator_of_surjective h.surjective, hs] at hb
    exact top_ne_bot hb

variable {C : (G : Type) → [Group G] → Prop}

/-- Every preprimitive action of degree at least `D` of a finite member of `C` has
`D` inequivalent binary colorings, each preserved only by elements acting
trivially. Only actions on finite types in `Type` are considered. -/
@[expose] public def HasRegularPatterns (C : (G : Type) → [Group G] → Prop) (D : ℕ) : Prop :=
  ∀ (G X : Type) [Group G] [Finite G] [MulAction G X] [Finite X],
    C G → IsPreprimitive G X → D ≤ Nat.card X →
      ∃ p : Fin D → X → Prop, ∀ i j (g : G), (∀ x, p i x = p j (g • x)) →
        i = j ∧ ∀ x : X, g • x = x

/-- Under the primitive bound, a class with witnesses admits a threshold
`D ≥ 2` for `D` inequivalent binary colorings with pointwise trivial action
of their stabilizers in all primitive actions of finite members on finite
sets of size at least `D`. -/
public theorem regular_patterns (h : PrimitiveBound) (hC : HasWitnesses C) :
    ∃ D : ℕ, 2 ≤ D ∧ HasRegularPatterns C D := by
  classical
  obtain ⟨K, hK, hprim⟩ := h
  have hbound (S : Type) [Group S] [Finite S] [IsSimpleGroup S]
      (hs : commutator S = ⊤) (hc : C S) : Nat.card S ≤ K.factorial := by
    obtain ⟨X, _, P, _, π, hπ⟩ := hC.witness hc
    have hinv : Invisible X π := by
      refine ⟨?_, hπ⟩
      intro g hg
      rw [show g = 1 from Subtype.ext (Equiv.ext hg), map_one]
    obtain ⟨Y, _, H, _, _, _, ρ, hρ⟩ := hinv.primitive hs
    let := Fintype.ofFinite Y
    let Q := (toPermHom H Y).range
    have ht : IsPreprimitive Q Y := image_primitive
    obtain ⟨σ, hσ⟩ := hρ.image
    have hle : Nat.card Y ≤ K := by
      by_contra! hlt
      rcases hprim Y Q ht hlt with ha | ⟨B, hB⟩
      · exact hσ.not_alternating hs (by omega) ha
      · obtain ⟨t, ht'⟩ := exists_ne (1 : S)
        obtain ⟨g, hg, he⟩ := hσ.lifts (B 0) t
        exact ht' (he.symm.trans ((congrArg σ (hB 0 0 g hg).2).trans (map_one σ)))
    calc
      Nat.card S ≤ Nat.card Q := Nat.card_le_card_of_surjective σ hσ.surjective
      _ ≤ Nat.card (Equiv.Perm Y) := Q.card_le_card_group
      _ ≤ K.factorial := by rw [Nat.card_perm]; exact Nat.factorial_le hle
  refine ⟨K + 2, by omega, ?_⟩
  intro G X _ _ _ _ hc ht hn
  let := Fintype.ofFinite X
  have : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  let P := (toPermHom G X).range
  have hp : C P := hC.image hc _ (toPermHom G X).rangeRestrict_surjective
  rcases hprim X P image_primitive (by omega) with ha | ⟨B, hB⟩
  · have hac : C (alternatingGroup X) := by
      let e := Subgroup.subgroupOfEquivOfLe ha
      exact hC.image (hC.subgroup hp _) e.toMonoidHom e.surjective
    have h5 : 5 ≤ Nat.card X := by omega
    have : IsSimpleGroup (alternatingGroup X) := alternatingGroup.isSimpleGroup h5
    have hle := hbound _ (commutator_alternatingGroup_eq_top h5) hac
    have hlt := Nat.mul_lt_mul_of_pos_right (show 2 < K + 1 by omega) (Nat.factorial_pos K)
    rw [← Nat.factorial_succ] at hlt
    have he := two_mul_nat_card_alternatingGroup (α := X)
    rw [Nat.card_perm] at he
    exact ((hlt.trans_le (Nat.factorial_le (show K + 1 ≤ Nat.card X by omega))).not_ge
      (he.symm.le.trans (Nat.mul_le_mul_left _ hle))).elim
  · let e := Fin.castLE (show K + 2 ≤ Nat.card X + 1 by omega)
    refine ⟨fun i x => x ∈ B (e i), ?_⟩
    intro i j g hg
    let σ : P := (toPermHom G X).rangeRestrict g
    have he : σ.val '' B (e i) = B (e j) := by
      ext x
      obtain ⟨y, rfl⟩ := σ.val.surjective x
      exact ⟨fun ⟨a, ha, he⟩ => (Iff.of_eq (hg y)).mp (σ.val.injective he ▸ ha),
        fun hy => ⟨y, (Iff.of_eq (hg y)).mpr hy, rfl⟩⟩
    obtain ⟨hij, hσ⟩ := hB _ _ σ he
    exact ⟨Fin.castLE_injective _ hij, fun x =>
      Equiv.congr_fun (congrArg Subtype.val hσ) x⟩

end DistinguishingSet

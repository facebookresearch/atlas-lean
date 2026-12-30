/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.MinimaxGroup
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.Schreier
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Logic.Relation
import Mathlib.Data.Fin.Tuple.Basic

/-! # Subgroups, quotients and extensions of minimax groups -/

open MathlibExt.GroupTheory.MinimaxFiniteImagesKourovka12Problem90Wanted
open Subgroup Relation

namespace MathlibExt.GroupTheory.Minimax

variable {G H : Type} [Group G] [Group H]

/-- The minimal condition descends along surjections. -/
public theorem minImage (h : HasMinCondition G) (f : G →* H) (hf : Function.Surjective f) :
    HasMinCondition H := by
  have : WellFoundedLT (Subgroup G) := h
  exact (InvImage.wf (Subgroup.comap f) wellFounded_lt).mono fun _ _ hlt ↦
    (comap_lt_comap_of_surjective hf).mpr hlt

/-- The minimal condition pulls back along embeddings. -/
private theorem minOfInjective (h : HasMinCondition H) (f : G →* H) (hf : Function.Injective f) :
    HasMinCondition G := by
  have : WellFoundedLT (Subgroup H) := h
  exact (InvImage.wf (Subgroup.map f) wellFounded_lt).mono fun _ _ hlt ↦
    (map_lt_map_iff_of_injective hf).mpr hlt

private theorem maxImage (h : HasMaxCondition G) (f : G →* H) (hf : Function.Surjective f) :
    HasMaxCondition H := by
  intro S
  have := (Group.fg_iff_subgroup_fg _).mpr (h (S.comap f))
  exact (Group.fg_iff_subgroup_fg _).mp
    (Group.fg_of_surjective (f.subgroupComap_surjective S hf))

private theorem maxOfInjective (h : HasMaxCondition H) (f : G →* H) (hf : Function.Injective f) :
    HasMaxCondition G := by
  intro S
  obtain ⟨s, hs, hfin⟩ := (fg_iff _).mp (h (S.map f))
  refine (fg_iff _).mpr ⟨f ⁻¹' s, ?_, hfin.preimage hf.injOn⟩
  apply map_injective hf
  rw [MonoidHom.map_closure, Set.image_preimage_eq_of_subset, hs]
  exact (show s ⊆ (S.map f : Set H) by rw [← hs]; exact subset_closure).trans <|
    fun _ ⟨x, _, he⟩ ↦ ⟨x, he⟩

private def Step (A B : Subgroup G) : Prop := A ≤ B ∧
  ∃ _ : (A.subgroupOf B).Normal,
    HasMaxCondition (B ⧸ A.subgroupOf B) ∨ HasMinCondition (B ⧸ A.subgroupOf B)

private theorem series : IsMinimax G ↔ ReflTransGen Step (⊥ : Subgroup G) ⊤ := by
  constructor
  · rintro ⟨n, S, h0, hn, h⟩
    rw [← hn, ← h0]
    exact Fin.induction (motive := fun i ↦ ReflTransGen Step (S 0) (S i))
      .refl (fun i ih ↦ ih.tail (h i)) (Fin.last n)
  · suffices ∀ B : Subgroup G, ReflTransGen Step ⊥ B →
        ∃ (n : ℕ) (S : Fin (n + 1) → Subgroup G), S 0 = ⊥ ∧ S (Fin.last n) = B ∧
          ∀ i : Fin n, Step (S i.castSucc) (S i.succ) from this ⊤
    intro B h
    induction h with
    | refl => exact ⟨0, fun _ ↦ ⊥, rfl, rfl, fun i ↦ i.elim0⟩
    | @tail A B _ hab ih =>
      obtain ⟨n, S, h0, hn, h⟩ := ih
      refine ⟨n + 1, Fin.snoc S B, ?_, Fin.snoc_last _ _, ?_⟩
      · exact (Fin.snoc_castSucc (α := fun _ : Fin (n + 2) ↦ Subgroup G) B S 0).trans h0
      · intro i
        induction i using Fin.lastCases with
        | last => rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, hn]; exact hab
        | cast i => rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]; exact h i

private theorem stepComap (f : G →* H) {A B : Subgroup H} (h : Step A B) :
    Step (A.comap f) (B.comap f) := by
  obtain ⟨hle, hn, ht⟩ := h
  let u := (QuotientGroup.mk' (A.subgroupOf B)).comp (f.subgroupComap B)
  have hk : (A.comap f).subgroupOf (B.comap f) = u.ker := by
    ext x
    exact (QuotientGroup.eq_one_iff (N := A.subgroupOf B) (f.subgroupComap B x)).symm
  refine ⟨comap_mono hle, ?_⟩
  rw [hk]
  let e := QuotientGroup.kerLift u
  refine ⟨inferInstance, ht.imp (fun h ↦ maxOfInjective h e (QuotientGroup.kerLift_injective u))
    (fun h ↦ minOfInjective h e (QuotientGroup.kerLift_injective u))⟩

private theorem stepMap (f : G →* H) {A B : Subgroup G} (h : Step A B) :
    Step (A.map f) (B.map f) := by
  obtain ⟨hle, hn, ht⟩ := h
  have hn' : ((A.map f).subgroupOf (B.map f)).Normal := by
    apply (normal_subgroupOf_iff (map_mono hle)).mpr
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨_, (normal_subgroupOf_iff hle).mp hn x y hx hy, by rw [map_mul, map_mul, map_inv]⟩
  let q := QuotientGroup.mk' ((A.map f).subgroupOf (B.map f))
  let u := q.comp (f.subgroupMap B)
  have hu : Function.Surjective u :=
    (QuotientGroup.mk'_surjective _).comp (f.subgroupMap_surjective B)
  have hk : A.subgroupOf B ≤ u.ker := by
    intro x hx
    exact (QuotientGroup.eq_one_iff (N := (A.map f).subgroupOf (B.map f))
      (f.subgroupMap B x)).mpr ⟨x, hx, rfl⟩
  have hs := QuotientGroup.lift_surjective_of_surjective _ u hu hk
  exact ⟨map_mono hle, hn', ht.imp (fun h ↦ maxImage h _ hs) (fun h ↦ minImage h _ hs)⟩

private theorem mapSeries (h : IsMinimax G) (f : G →* H) :
    ReflTransGen Step ⊥ f.range := by
  have ht : ReflTransGen Step ((⊥ : Subgroup G).map f) ((⊤ : Subgroup G).map f) :=
    ReflTransGen.lift (Subgroup.map f) (fun _ _ ↦ stepMap f) _ _ (series.mp h)
  rwa [Subgroup.map_bot, Subgroup.map_top] at ht

private theorem comapSeries (h : IsMinimax H) (f : G →* H) :
    ReflTransGen Step f.ker ⊤ := by
  have ht : ReflTransGen Step ((⊥ : Subgroup H).comap f) ((⊤ : Subgroup H).comap f) :=
    ReflTransGen.lift (Subgroup.comap f) (fun _ _ ↦ stepComap f) _ _ (series.mp h)
  rwa [MonoidHom.comap_bot, Subgroup.comap_top] at ht

/-- A group satisfying one of the two chain conditions is minimax. -/
public theorem of_chainCondition (h : HasMaxCondition G ∨ HasMinCondition G) : IsMinimax G := by
  apply series.mpr
  apply ReflTransGen.single
  refine ⟨bot_le, ?_⟩
  rw [bot_subgroupOf]
  let e := (QuotientGroup.quotientBot).trans (Subgroup.topEquiv (G := G))
  exact ⟨inferInstance, h.imp (fun h ↦ maxOfInjective h e.toMonoidHom e.injective)
    (fun h ↦ minOfInjective h e.toMonoidHom e.injective)⟩

/-- Minimaxity passes to subgroups. -/
public theorem subgroup (h : IsMinimax G) (S : Subgroup G) : IsMinimax S := by
  apply series.mpr
  simpa only [(MonoidHom.ker_eq_bot_iff S.subtype).mpr S.subtype_injective]
    using comapSeries h S.subtype

/-- Minimaxity passes to homomorphic images. -/
public theorem image (h : IsMinimax G) (f : G →* H) (hf : Function.Surjective f) :
    IsMinimax H := by
  apply series.mpr
  simpa only [f.range_eq_top_of_surjective hf] using mapSeries h f

/-- A group is minimax if both the kernel and codomain of a homomorphism are minimax. -/
public theorem of_kernel (f : G →* H) (hk : IsMinimax f.ker) (hh : IsMinimax H) :
    IsMinimax G := by
  have h := mapSeries hk f.ker.subtype
  rw [subtype_range] at h
  exact series.mpr (h.trans (comapSeries hh f))

/-- A group with a minimax normal subgroup and minimax quotient is minimax. -/
public theorem extension (N : Subgroup G) [N.Normal] (hN : IsMinimax N)
    (hQ : IsMinimax (G ⧸ N)) : IsMinimax G := by
  apply of_kernel (QuotientGroup.mk' N) _ hQ
  rwa [QuotientGroup.ker_mk']

/-- Finite groups are minimax. -/
public theorem of_finite (G : Type) [Group G] [Finite G] : IsMinimax G :=
  of_chainCondition (.inl fun S ↦ (Group.fg_iff_subgroup_fg S).mp inferInstance)

/-- A group admitting an injection into a minimax group is minimax. -/
public theorem of_injective (h : IsMinimax H) (f : G →* H) (hf : Function.Injective f) :
    IsMinimax G := by
  apply of_kernel f _ h
  rw [(MonoidHom.ker_eq_bot_iff f).mpr hf]
  exact of_finite _

/-- A product of two minimax groups is minimax. -/
private theorem prod (h : IsMinimax G) (k : IsMinimax H) : IsMinimax (G × H) := by
  let f := MonoidHom.fst G H
  apply of_kernel f _ h
  apply of_injective k ((MonoidHom.snd G H).comp f.ker.subtype)
  intro a b hab
  exact Subtype.ext (Prod.ext ((show a.val.1 = 1 from a.property).trans
    (show b.val.1 = 1 from b.property).symm) hab)

/-- The join of two minimax subgroups of an abelian group is minimax. -/
public theorem sup {A : Type} [CommGroup A] {S T : Subgroup A} (h : IsMinimax S)
    (k : IsMinimax T) : IsMinimax (S ⊔ T : Subgroup A) := by
  let f : S × T →* A := S.subtype.coprod T.subtype
  let g := f.codRestrict (S ⊔ T : Subgroup A) (fun x ↦ mul_mem_sup x.1.property x.2.property)
  apply image (prod h k) g
  intro x
  obtain ⟨s, hs, t, ht, he⟩ := Subgroup.mem_sup.mp x.property
  exact ⟨(⟨s, hs⟩, ⟨t, ht⟩), Subtype.ext he⟩

/-- Finitely generated abelian groups are minimax. -/
public theorem of_fg (A : Type) [CommGroup A] [Group.FG A] : IsMinimax A := by
  apply of_chainCondition
  left
  intro S
  have hfin : Module.Finite ℤ S.toAddSubgroup.toIntSubmodule :=
    Module.Finite.of_fg (IsNoetherian.noetherian _)
  exact (Group.fg_iff_subgroup_fg _).mp
    (GroupFG.iff_add_fg.mpr (Module.Finite.iff_addGroup_fg.mp hfin))

/-- To establish minimaxity for a finitely generated group it suffices to treat its derived
subgroup, since the abelianization is finitely generated. -/
public theorem of_commutator [Group.FG G] (h : IsMinimax (_root_.commutator G)) : IsMinimax G := by
  have := Group.fg_of_surjective (Group.Abelianization.surjective_of G)
  apply of_kernel Group.Abelianization.of _ (of_fg _)
  rwa [Group.Abelianization.ker_of]

end MathlibExt.GroupTheory.Minimax

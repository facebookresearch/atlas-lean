/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.MinimaxFiniteImagesKourovka12Problem90.AbelianLayers
public import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.IndexNSmul
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.LinearAlgebra.FreeModule.PID

/-! # Residual derived series and elementary sections -/

open MathlibExt.GroupTheory.MinimaxFiniteImagesKourovka12Problem90Wanted
open Subgroup

namespace MathlibExt.GroupTheory.Minimax

variable (G : Type) [Group G]

/-- The intersection of the inverse images of the `i`th derived terms in all finite quotients. -/
@[expose] public def residualTerm (i : ℕ) : Subgroup G :=
  ⨅ N : FiniteIndexNormalSubgroup G, Subgroup.derivedSeries G i ⊔ N.toSubgroup

/-- Each residual derived term is normal. -/
public instance normalResidualTerm (i : ℕ) : (residualTerm G i).Normal := by
  unfold residualTerm
  exact normal_iInf_normal fun N ↦ inferInstance

private theorem derived_le (i : ℕ) : Subgroup.derivedSeries G i ≤ residualTerm G i :=
  le_iInf fun _ ↦ le_sup_left

/-- The residual term has precisely the prescribed image in every finite quotient. -/
public theorem mapResidualTerm {G Q : Type} [Group G] [Group Q] [Finite Q] (f : G →* Q)
    (hf : Function.Surjective f) (i : ℕ) :
    (residualTerm G i).map f = Subgroup.derivedSeries Q i := by
  rw [← Subgroup.map_derivedSeries_eq hf i]
  refine le_antisymm (map_le_iff_le_comap.mpr ?_) (map_mono (derived_le G i))
  rw [comap_map_eq]
  exact iInf_le (fun N : FiniteIndexNormalSubgroup G ↦ Subgroup.derivedSeries G i ⊔ N.toSubgroup)
    (.ofSubgroup f.ker)

private theorem commutator_le_next (i : ℕ) :
    ⁅residualTerm G i, residualTerm G i⁆ ≤ residualTerm G (i + 1) := by
  refine le_iInf fun N ↦ ?_
  let q := QuotientGroup.mk' N.toSubgroup
  have hq := QuotientGroup.mk'_surjective N.toSubgroup
  rw [← QuotientGroup.ker_mk' N.toSubgroup, ← comap_map_eq, ← map_le_iff_le_comap,
    map_commutator, mapResidualTerm _ hq, Subgroup.map_derivedSeries_eq hq,
    Subgroup.derivedSeries_succ]

/-- Every quotient by a residual derived term is residually finite. -/
public theorem quotientRF (i : ℕ) : Group.ResiduallyFinite (G ⧸ residualTerm G i) := by
  apply Group.residuallyFinite_of_forall_exists_finite_monoidHom.{0}
  intro x hx
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (residualTerm G i) x
  rw [QuotientGroup.mk'_apply, Ne, QuotientGroup.eq_one_iff, residualTerm, mem_iInf,
    not_forall] at hx
  obtain ⟨N, hN⟩ := hx
  let M := Subgroup.derivedSeries G i ⊔ N.toSubgroup
  have : M.FiniteIndex := finiteIndex_of_le (show N.toSubgroup ≤ M from le_sup_right)
  have h : residualTerm G i ≤ M := iInf_le _ N
  refine ⟨G ⧸ M, inferInstance, inferInstance,
    QuotientGroup.map _ M (MonoidHom.id G) h, ?_⟩
  exact fun he ↦ hN ((QuotientGroup.eq_one_iff (N := M) g).mp he)

/-- The image of one residual term modulo the next one. -/
@[expose] public def layer (i : ℕ) : Subgroup (G ⧸ residualTerm G (i + 1)) :=
  (residualTerm G i).map (QuotientGroup.mk' (residualTerm G (i + 1)))

/-- Each residual layer is normal in the quotient by the next term. -/
public instance normalLayer (i : ℕ) : (layer G i).Normal :=
  (normalResidualTerm G i).map _ (QuotientGroup.mk'_surjective _)

/-- Consecutive residual derived terms have abelian quotient. -/
public instance commutativeLayer (i : ℕ) : IsMulCommutative (layer G i) := by
  rw [← commutator_self_eq_bot_iff, layer, ← map_commutator, Subgroup.map_eq_bot_iff,
    QuotientGroup.ker_mk']
  exact commutator_le_next G i

private instance residuallyFiniteLayer (i : ℕ) : Group.ResiduallyFinite (layer G i) := by
  have := quotientRF G (i + 1)
  infer_instance

/-- Elementary abelian sections of `G` have rank at most `r`, independently of the prime. -/
@[expose] public def SectionBound (r : ℕ) : Prop :=
  ∀ (S : Subgroup G) (E : Type) [CommGroup E] [Finite E] (f : S →* E),
    Function.Surjective f → ∀ p : ℕ, p.Prime → (∀ x : E, x ^ p = 1) → Nat.card E ≤ p ^ r

/-- A uniform bound on elementary abelian sections of all finite images. -/
@[expose] public def FiniteSectionBound (r : ℕ) : Prop :=
  ∀ (Q : Type) [Group Q] [Finite Q] (f : G →* Q), Function.Surjective f → SectionBound Q r

variable {G}

/-- Each residual layer of a minimax group is minimax. -/
public theorem minimaxLayer (h : IsMinimax G) (i : ℕ) : IsMinimax (layer G i) :=
  subgroup (image h _ (QuotientGroup.mk'_surjective _)) _

private theorem fgBound {A E : Type} [CommGroup A] [IsMulTorsionFree A] [Group.FG A]
    [CommGroup E] (f : A →* E) (hf : Function.Surjective f) (p : ℕ) (hp : p.Prime)
    (he : ∀ x : E, x ^ p = 1) : Nat.card E ≤ p ^ Module.finrank ℤ (Additive A) := by
  have : HasUniqueDiv (Additive A) := IsAddTorsionFree.hasUniqueDiv
  have hle : (nsmulAddMonoidHom (α := Additive A) p).range ≤ f.ker.toAddSubgroup := by
    rintro _ ⟨a, rfl⟩
    change f (a.toMul ^ p) = 1
    rw [map_pow, he]
  have hd := AddSubgroup.index_dvd_of_le hle
  rw [index_toAddSubgroup, index_ker, f.range_eq_top_of_surjective hf,
    AddSubgroup.index_range_nsmul] at hd
  rw [← Nat.card_congr (Subgroup.topEquiv (G := E)).toEquiv]
  exact Nat.le_of_dvd (pow_pos hp.pos _) hd

private theorem torsionFreeBound {A : Type} [CommGroup A] [IsMulTorsionFree A]
    (h : IsMinimax A) : ∃ r, SectionBound A r := by
  obtain ⟨F, hF, ht, -⟩ := divisibleQuotient h
  have : Group.FG F := (Group.fg_iff_subgroup_fg _).mpr hF
  refine ⟨Module.finrank ℤ (Additive F), ?_⟩
  intro S E _ _ f hf p hp he
  choose u hu using hf
  let C := closure (Set.range u)
  have : Group.FG C := (Group.fg_iff_subgroup_fg _).mpr <|
    (fg_iff _).mpr ⟨_, rfl, Set.finite_range u⟩
  have hs : Function.Surjective (f.comp C.subtype) := fun x ↦
    ⟨⟨u x, subset_closure ⟨x, rfl⟩⟩, hu x⟩
  let j := S.subtype.comp C.subtype
  let g := (QuotientGroup.mk' F).comp j
  have : Group.FG g.range := Group.fg_of_surjective g.rangeRestrict_surjective
  have : Finite g.range := CommGroup.finite_of_fg_isMulTorsion _ fun x ↦
    (Function.Injective.isOfFinOrder_iff g.range.subtype_injective).mp (ht x)
  let n := Nat.card g.range
  have hn : n ≠ 0 := Nat.card_pos.ne'
  have hnF (x : C) : j x ^ n ∈ F := by
    rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply, map_pow]
    exact congrArg Subtype.val (pow_card_eq_one' (x := g.rangeRestrict x))
  let b := ((powMonoidHom n).comp j).codRestrict F hnF
  have hb : Function.Injective b := by
    intro x y hxy
    apply C.subtype_injective
    apply S.subtype_injective
    exact IsMulTorsionFree.eq_of_pow_eq_pow_of_commute hn (Commute.all (j x) (j y))
      (congrArg Subtype.val hxy)
  apply (fgBound _ hs p hp he).trans
  exact Nat.pow_le_pow_right hp.pos (LinearMap.finrank_le_finrank_of_injective
    (f := b.toAdditive.toIntLinearMap) hb)

private theorem boundImage {Q : Type} [Group Q] {r : ℕ} (h : SectionBound G r)
    (f : G →* Q) (hf : Function.Surjective f) : SectionBound Q r := by
  intro S E _ _ g hg
  exact h (S.comap f) E (g.comp (f.subgroupComap S))
    (hg.comp (f.subgroupComap_surjective S hf))

private theorem extensionBound (N : Subgroup G) [N.Normal] {r s : ℕ}
    (hN : SectionBound N r) (hQ : SectionBound (G ⧸ N) s) : SectionBound G (r + s) := by
  intro S E _ _ f hf p hp he
  let g := f.comp (N.subtype.subgroupComap S)
  have hg : Nat.card g.range ≤ p ^ r :=
    hN _ _ g.rangeRestrict g.rangeRestrict_surjective p hp fun x ↦ Subtype.ext (he x)
  let q := QuotientGroup.mk' N
  let u := q.subgroupMap S
  let v := (QuotientGroup.mk' g.range).comp f
  have hv : Function.Surjective v := (QuotientGroup.mk'_surjective _).comp hf
  have hk : u.ker ≤ v.ker := by
    intro x hx
    have hxN : (x : G) ∈ N := (QuotientGroup.eq_one_iff _).mp (congrArg Subtype.val hx)
    exact (QuotientGroup.eq_one_iff _).mpr ⟨⟨⟨x, hxN⟩, x.property⟩, rfl⟩
  let e := (QuotientGroup.quotientKerEquivOfSurjective u (q.subgroupMap_surjective S)).symm
  have hb : Nat.card (E ⧸ g.range) ≤ p ^ s := by
    apply hQ (S.map q) _ ((QuotientGroup.lift u.ker v hk).comp e.toMonoidHom)
      ((QuotientGroup.lift_surjective_of_surjective _ _ hv hk).comp e.surjective) p hp
    intro x
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective g.range x
    rw [← map_pow, he, map_one]
  rw [card_eq_card_quotient_mul_card_subgroup g.range, pow_add, Nat.mul_comm (p ^ r)]
  exact Nat.mul_le_mul hb hg

private theorem abelianBound {A : Type} [CommGroup A] [Group.ResiduallyFinite A]
    (h : IsMinimax A) : ∃ r, SectionBound A r := by
  let T := CommGroup.torsion A
  have : Finite T := finiteTorsion h
  obtain ⟨r, hr⟩ := torsionFreeBound (image h _ (QuotientGroup.mk'_surjective T))
  refine ⟨Nat.card T + r, extensionBound T ?_ hr⟩
  intro S E _ _ f hf p hp _
  exact (Nat.card_le_card_of_surjective _ hf).trans <|
    S.card_le_card_group.trans (Nat.lt_pow_self hp.one_lt).le

open scoped IsMulCommutative in
private theorem boundAt (h : IsMinimax G) (i : ℕ) :
    ∃ r, SectionBound (G ⧸ residualTerm G i) r := by
  induction i with
  | zero =>
    have h0 : residualTerm G 0 = ⊤ := by simp [residualTerm]
    have : Subsingleton (G ⧸ residualTerm G 0) := by
      rw [h0]
      exact QuotientGroup.subsingleton_quotient_top
    refine ⟨0, ?_⟩
    intro S E _ _ f hf p hp he
    have := hf.subsingleton
    simp
  | succ i ih =>
    obtain ⟨r, hr⟩ := ih
    obtain ⟨s, hs⟩ := abelianBound (minimaxLayer h i)
    have hle : residualTerm G (i + 1) ≤ residualTerm G i :=
      iInf_mono fun _ ↦ sup_le_sup_right (Subgroup.derivedSeries_antitone G (Nat.le_succ i)) _
    let e := (QuotientGroup.quotientQuotientEquivQuotient _ _ hle).symm
    exact ⟨_, extensionBound (layer G i) hs (boundImage hr e.toMonoidHom e.surjective)⟩

/-- Finite images of a soluble minimax group have uniformly bounded elementary sections. -/
public theorem sectionBounds [Group.IsSolvable G] (h : IsMinimax G) :
    ∃ r, FiniteSectionBound G r := by
  obtain ⟨l, hl⟩ := Group.IsSolvable.solvable (G := G)
  obtain ⟨r, hr⟩ := boundAt h l
  refine ⟨r, ?_⟩
  intro Q _ _ f hf
  have hk : residualTerm G l ≤ f.ker := by
    rw [← Subgroup.map_eq_bot_iff, mapResidualTerm _ hf, ← Subgroup.map_derivedSeries_eq hf,
      hl, Subgroup.map_bot]
  exact boundImage hr _ (QuotientGroup.lift_surjective_of_surjective _ f hf hk)

end MathlibExt.GroupTheory.Minimax

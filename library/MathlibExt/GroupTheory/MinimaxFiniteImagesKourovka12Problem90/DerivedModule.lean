/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.MinimaxFiniteImagesKourovka12Problem90.AdditiveMinimax
public import MathlibExt.GroupTheory.MinimaxFiniteImagesKourovka12Problem90.SectionBounds
import MathlibExt.GroupTheory.FiniteAbelian.Torsion
import Mathlib.GroupTheory.Commutator.Finite
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.RingTheory.Ideal.Quotient.Index
import Mathlib.RingTheory.Finiteness.Nakayama

/-! # Finite sections of the derived module

For a finitely generated group the abelianization of its derived group is a finitely
generated module over the integral group ring of its abelianization. For maximal ideals
containing the annihilator, Nakayama's lemma makes the residue module nonzero. The bound
on finite sections applies because a finite derived subgroup of a finitely generated group
survives in a finite quotient.
-/

open MathlibExt.GroupTheory.MinimaxFiniteImagesKourovka12Problem90Wanted
open scoped commutatorElement

namespace MathlibExt.GroupTheory.Minimax

variable {H : Type} [Group H] [Group.FG H]

omit [Group.FG H] in
private theorem towerIndex (S : Subgroup H) [S.FiniteIndex] (T : Subgroup S) [T.FiniteIndex] :
    (T.map S.subtype).FiniteIndex := by
  rw [Subgroup.finiteIndex_iff, Subgroup.index_map_subtype]
  exact mul_ne_zero Subgroup.index_ne_zero Subgroup.index_ne_zero

open scoped IsMulCommutative in
private theorem derivedVisible [Finite (commutator H)] :
    ∃ K : Subgroup H, K.Normal ∧ K.FiniteIndex ∧ Disjoint K (commutator H) := by
  have : Finite (commutatorSet H) := by
    apply Set.finite_coe_iff.mpr
    have ht := Set.finite_coe_iff.mp (inferInstance : Finite (commutator H))
    rw [commutator_eq_closure] at ht
    exact ht.subset Subgroup.subset_closure
  let Z := Subgroup.center H
  let T := CommGroup.torsion Z
  have : Finite T := by
    have ht := AddCommGroup.finite_torsion_of_fg (Additive Z)
    exact Finite.of_injective (fun x : T ↦
      (⟨Additive.ofMul x.val, x.property⟩ : AddCommGroup.torsion (Additive Z)))
      fun _ _ e ↦ Subtype.ext (congrArg (fun y ↦ y.val.toMul) e)
  let n := Nat.card T
  let L := (powMonoidHom (α := Z) n).range
  have : L.FiniteIndex := Subgroup.finiteIndex_range_powMonoidHom_of_fg Z Nat.card_pos.ne'
  refine ⟨L.map Z.subtype, Subgroup.normal_of_le_center (Subgroup.map_subtype_le L),
    towerIndex Z L, Subgroup.disjoint_def.mpr ?_⟩
  rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩ hx
  have hz : IsOfFinOrder (z ^ n) := by
    apply (Function.Injective.isOfFinOrder_iff Z.subtype_injective).mp
    exact (Function.Injective.isOfFinOrder_iff (commutator H).subtype_injective).mpr
      (isOfFinOrder_of_finite (⟨_, hx⟩ : commutator H))
  let t : T := ⟨z, hz.of_pow Nat.card_pos.ne'⟩
  exact congrArg (fun y : T ↦ y.val.val) (pow_card_eq_one' (x := t))

private theorem visibleBound {r : ℕ} (h : FiniteSectionBound H r)
    (U : Subgroup H) [U.FiniteIndex] {E : Type} [CommGroup E] [Finite E]
    (f : commutator U →* E) (hf : Function.Surjective f)
    (hn : (f.ker.map (commutator U).subtype).Normal) (p : ℕ) (hp : p.Prime)
    (he : ∀ x : E, x ^ p = 1) : Nat.card E ≤ p ^ r := by
  let D := commutator U
  let N := f.ker.map D.subtype
  let q := QuotientGroup.mk' N
  have hq := QuotientGroup.mk'_surjective N
  have : Finite (commutator (U ⧸ N)) := by
    rw [← map_commutator_of_surjective hq]
    have hk : f.ker ≤ (q.subgroupMap D).ker := by
      intro x hx
      apply Subtype.ext
      exact (QuotientGroup.eq_one_iff (N := N) x.val).mpr (Subgroup.mem_map_of_mem _ hx)
    have := Finite.of_equiv E (QuotientGroup.quotientKerEquivOfSurjective f hf).symm.toEquiv
    exact Finite.of_surjective _ (QuotientGroup.lift_surjective_of_surjective _ _
      (q.subgroupMap_surjective D) hk)
  obtain ⟨K, _, hK, hd⟩ := derivedVisible (H := U ⧸ N)
  let L := (K.comap q).map U.subtype
  have : L.FiniteIndex := towerIndex U (K.comap q)
  let v := QuotientGroup.mk' L.normalCore
  let w := v.comp U.subtype
  let u := w.subgroupMap D
  have hk : u.ker ≤ f.ker := by
    intro x hx
    have hm : (x.val : H) ∈ L.normalCore :=
      (QuotientGroup.eq_one_iff _).mp (congrArg Subtype.val (show u x = 1 from hx))
    obtain ⟨y, hy, hyx⟩ := L.normalCore_le hm
    have heq : y = x.val := U.subtype_injective hyx
    subst y
    have hmem : q x.val ∈ commutator (U ⧸ N) := by
      rw [← map_commutator_of_surjective hq]
      exact Subgroup.mem_map_of_mem q x.property
    have hn' : x.val ∈ N := (QuotientGroup.eq_one_iff _).mp
      (Subgroup.disjoint_def.mp hd hy hmem)
    obtain ⟨z, hz, hzx⟩ := hn'
    exact (D.subtype_injective hzx) ▸ hz
  let e := (QuotientGroup.quotientKerEquivOfSurjective u (w.subgroupMap_surjective D)).symm
  exact h _ v (QuotientGroup.mk'_surjective _) (D.map w) E
    ((QuotientGroup.lift u.ker f hk).comp e.toMonoidHom)
    ((QuotientGroup.lift_surjective_of_surjective _ _ hf hk).comp e.surjective) p hp he

open scoped IsMulCommutative in
private theorem generatedCommutators {U : Type} [Group U] (N : Subgroup U) [N.Normal]
    (S : Set U) (hS : Subgroup.closure S = ⊤) (h : ∀ x ∈ S, ∀ y ∈ S, ⁅x, y⁆ ∈ N) :
    commutator U ≤ N := by
  let q := QuotientGroup.mk' N
  have ht : Subgroup.closure (q '' S) = ⊤ := by
    rw [← MonoidHom.map_closure, hS, Subgroup.map_top_of_surjective _
      (QuotientGroup.mk'_surjective N)]
  have hc : (q '' S).Pairwise Commute := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _
    rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).mpr (h x hx y hy)
  have hcomm := Subgroup.isMulCommutative_closure hc
  rw [ht] at hcomm
  apply Subgroup.Normal.quotient_commutative_iff_commutator_le.mp
  exact ⟨⟨fun x y ↦ congrArg Subtype.val
    (mul_comm (⟨x, trivial⟩ : (⊤ : Subgroup (U ⧸ N))) ⟨y, trivial⟩)⟩⟩

private abbrev Derived (U : Type) [Group U] := Additive (Group.Abelianization (commutator U))

private theorem finiteModule (U : Type) [Group U] [Group.FG U]
    (R : Type) [CommRing R] [Module R (Derived U)]
    (hn : ∀ L : Submodule R (Derived U),
      ((L.toAddSubgroup.toSubgroup.comap Group.Abelianization.of).map
        (commutator U).subtype).Normal) : Module.Finite R (Derived U) := by
  let D := commutator U
  let q : D →* Group.Abelianization D := Group.Abelianization.of
  obtain ⟨S, hS, hs⟩ := Group.fg_iff.mp (inferInstance : Group.FG U)
  have : Finite S := hs.to_subtype
  let c (x y : U) : D := ⟨⁅x, y⁆, Subgroup.commutator_mem_commutator
    (Subgroup.mem_top x) (Subgroup.mem_top y)⟩
  let s := Set.range (fun t : S × S ↦ Additive.ofMul (q (c t.1 t.2)))
  let L : Submodule R (Derived U) := Submodule.span R s
  let N := (L.toAddSubgroup.toSubgroup.comap q).map D.subtype
  have : N.Normal := hn L
  have hle : D ≤ N := by
    apply generatedCommutators N S hS
    intro x hx y hy
    refine ⟨c x y, ?_, rfl⟩
    exact Submodule.subset_span (show Additive.ofMul (q (c x y)) ∈ s from
      ⟨(⟨x, hx⟩, ⟨y, hy⟩), rfl⟩)
  have hL : L = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨a, ha⟩ := Group.Abelianization.surjective_of D x.toMul
    obtain ⟨b, hb, he⟩ := hle a.property
    have he' : Additive.ofMul (q b) = x :=
      congrArg Additive.ofMul ((congrArg q (D.subtype_injective he)).trans ha)
    exact he' ▸ (show Additive.ofMul (q b) ∈ L from hb)
  exact Module.Finite.of_fg_top (hL ▸ (show L.FG from Submodule.fg_span (Set.finite_range _)))

private theorem conjugationModule (U : Type) [Group U] [Group.FG U] :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra.FiniteType ℤ R) (_ : Module R (Derived U)),
      Module.Finite R (Derived U) ∧ ∀ L : Submodule R (Derived U),
        ((L.toAddSubgroup.toSubgroup.comap Group.Abelianization.of).map
          (commutator U).subtype).Normal := by
  let D := commutator U
  let q : D →* Group.Abelianization D := Group.Abelianization.of
  let C : U →* MulAut D := MulAut.conjNormal
  let ρ : U →* Module.End ℤ (Derived U) := {
    toFun u := (Group.Abelianization.map (C u).toMonoidHom).toAdditive.toIntLinearMap
    map_one' := by
      rw [map_one]
      exact congrArg
        (fun f : Group.Abelianization D →* Group.Abelianization D ↦ f.toAdditive.toIntLinearMap)
        (Group.Abelianization.map_id (G := D))
    map_mul' u v := by
      rw [map_mul]
      exact congrArg
        (fun f : Group.Abelianization D →* Group.Abelianization D ↦ f.toAdditive.toIntLinearMap)
        (Group.Abelianization.map_comp (C v).toMonoidHom (C u).toMonoidHom).symm }
  have hk : D ≤ ρ.ker := by
    intro g hg
    apply LinearMap.ext
    intro x
    obtain ⟨y, hy⟩ := Group.Abelianization.surjective_of D x.toMul
    change (Group.Abelianization.map (C g).toMonoidHom) x.toMul = x.toMul
    rw [← hy, Group.Abelianization.map_of]
    let a : D := ⟨g, hg⟩
    change q (a * y * a⁻¹) = q y
    simp [mul_assoc]
  let B := Group.Abelianization U
  let R := MonoidAlgebra ℤ B
  have hfg : Group.FG B := Group.fg_of_surjective (Group.Abelianization.surjective_of U)
  let φ : B →* Module.End ℤ (Derived U) := QuotientGroup.lift D ρ hk
  let ψ := MonoidAlgebra.lift ℤ _ B φ
  let : Module R (Derived U) := Module.compHom (Derived U) ψ.toRingHom
  have hn (L : Submodule R (Derived U)) : (L.toAddSubgroup.toSubgroup.comap q |>.map
      D.subtype).Normal := by
    constructor
    rintro _ ⟨x, hx, rfl⟩ g
    refine ⟨C g x, ?_, rfl⟩
    let a : B := Group.Abelianization.of g
    have he := L.smul_mem (MonoidAlgebra.of ℤ B a) (show Additive.ofMul (q x) ∈ L from hx)
    change ψ (MonoidAlgebra.of ℤ B a) (Additive.ofMul (q x)) ∈ L at he
    rw [show ψ (MonoidAlgebra.of ℤ B a) = φ a from MonoidAlgebra.lift_of _ _] at he
    change Additive.ofMul (Group.Abelianization.map (C g).toMonoidHom (q x)) ∈ L at he
    rw [show q x = Group.Abelianization.of x from rfl, Group.Abelianization.map_of] at he
    exact he
  exact ⟨R, inferInstance, MonoidAlgebra.finiteType_iff_group_fg.mpr hfg, inferInstance,
    finiteModule U R hn, hn⟩

private theorem residueSection {R M : Type} [CommRing R] [AddCommGroup M]
    [Module R M] [Module.Finite R M] (I : Ideal R) (hi : I.IsMaximal)
    (ha : Module.annihilator R M ≤ I) [Finite (R ⧸ I)] (p : ℕ) (hp : (p : R ⧸ I) = 0) :
    ∃ L : Submodule R M, Finite (M ⧸ L) ∧ Nat.card (R ⧸ I) ≤ Nat.card (M ⧸ L) ∧
      ∀ x : M ⧸ L, p • x = 0 := by
  let L := I • (⊤ : Submodule R M)
  have hL : L ≠ ⊤ := by
    intro he
    obtain ⟨a, haI, hzero⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
      I ⊤ Module.Finite.fg_top he.ge
    have hai : a ∈ I := ha (Module.mem_annihilator.mpr fun m ↦ hzero m Submodule.mem_top)
    exact I.one_notMem (by simpa using I.sub_mem hai haI)
  have : Nontrivial (M ⧸ L) := Submodule.Quotient.nontrivial_iff.mpr hL
  have : Finite (M ⧸ L) := Submodule.finite_quotient_smul I Module.Finite.fg_top
  have hkill (a : R) (ha : a ∈ I) (x : M ⧸ L) : a • x = 0 := by
    obtain ⟨y, rfl⟩ := L.mkQ_surjective x
    rw [← map_smul]
    exact (Submodule.Quotient.mk_eq_zero L).mpr
      (Submodule.smul_mem_smul ha (Submodule.mem_top (R := R) (x := y)))
  refine ⟨L, inferInstance, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := exists_ne (0 : M ⧸ L)
    let b := LinearMap.toSpanSingleton R (M ⧸ L) x
    have hk : I = LinearMap.ker b := by
      apply hi.eq_of_le
      · intro he
        have hb : b 1 = 0 := LinearMap.mem_ker.mp (by rw [he]; exact Submodule.mem_top)
        exact hx (by simpa [b] using hb)
      · exact fun a ha ↦ hkill a ha x
    rw [hk, Nat.card_congr b.quotKerEquivRange.toEquiv]
    exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  · intro x
    rw [← Nat.cast_smul_eq_nsmul R]
    exact hkill p (Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_natCast, hp])) x

/-- Let $H$ be a finitely generated group. If the elementary abelian sections of its finite
images have uniformly bounded rank, then for every finite-index subgroup $U$ of $H$ the
abelianization of the derived subgroup of $U$ is minimax. -/
public theorem derivedMinimax {r : ℕ} (h : FiniteSectionBound H r)
    (U : Subgroup H) [U.FiniteIndex] : IsMinimax (Group.Abelianization (commutator U)) := by
  obtain ⟨R, _, _, _, hfg, hn⟩ := conjugationModule U
  refine moduleMinimax (R := R) (M := Derived U) (r := r) ?_
  intro I hi ha p hp hc
  have := finiteResidue R I hi
  obtain ⟨L, hf, hcard, he⟩ := residueSection I hi ha p hc
  let f := L.mkQ.toAddMonoidHom.toMultiplicative.comp
    (Group.Abelianization.of (G := commutator U))
  have hs : Function.Surjective f := by
    intro x
    obtain ⟨y, hy⟩ := L.mkQ_surjective x.toAdd
    obtain ⟨z, hz⟩ := Group.Abelianization.surjective_of (commutator U) y.toMul
    have he : Additive.ofMul (Group.Abelianization.of z) = y := hz
    exact ⟨z, (congrArg L.mkQ he).trans hy⟩
  have hk : f.ker = L.toAddSubgroup.toSubgroup.comap Group.Abelianization.of := by
    ext x
    exact Submodule.Quotient.mk_eq_zero L
  have hn' : (f.ker.map (commutator U).subtype).Normal := by rw [hk]; exact hn L
  exact hcard.trans (visibleBound h U f hs hn' p hp fun x ↦ he x.toAdd)

end MathlibExt.GroupTheory.Minimax

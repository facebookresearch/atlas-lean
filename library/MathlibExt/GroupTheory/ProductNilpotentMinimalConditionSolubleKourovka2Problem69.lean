/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.Solvable
import Mathlib.Algebra.Module.ZMod
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.Tactic.Group
import MathlibExt.GroupTheory.BinaryBranchShift.SectionIndex
import MathlibExt.GroupTheory.KegelWielandt
import MathlibExt.GroupTheory.ProductNilpotentMinimalConditionKourovka2Problem69

/-!
# Solubility of a product of nilpotent groups with the minimum condition

Each factor has a divisible central subgroup of finite index. These subgroups commute
by part (b). The centre of the normal core of their common centralizer contains both
subgroups and hence has finite index. Apply the Kegel–Wielandt theorem to the quotient
by this abelian normal subgroup.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 2.69 (N. F.
Sesekin). UnsolvedMath record UM-00700139 (`KOU-2.69`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.
-/

open Subgroup Group
open MathlibExt.GroupTheory.BinaryBranchShift (nested_index)
open scoped commutatorElement Pointwise

namespace MathlibExt.GroupTheory.ProductNilpotentMinimalConditionKourovka2Problem69Wanted

variable {G : Type} [Group G]

/-! ## Divisible central subgroups of finite index -/

private def Roots (C : Subgroup G) : Prop := ∀ n : ℕ, n ≠ 0 → ∀ x ∈ C, ∃ y ∈ C, y ^ n = x

private lemma wfSub [WellFoundedLT (Subgroup G)] (H : Subgroup G) : WellFoundedLT (Subgroup H) :=
  (show StrictMono (Subgroup.map H.subtype) from fun _ _ h =>
    (map_lt_map_iff_of_injective H.subtype_injective).mpr h).wellFoundedLT

private lemma wfImg {F : Type} [Group F] [WellFoundedLT (Subgroup G)] {f : G →* F}
    (hf : Function.Surjective f) : WellFoundedLT (Subgroup F) :=
  (show StrictMono (Subgroup.comap f) from fun _ _ h =>
    (comap_lt_comap_of_surjective hf).mpr h).wellFoundedLT

private lemma boundedFinite {E : Type} [CommGroup E] [WellFoundedLT (Subgroup E)]
    (n : ℕ) (hn : n ≠ 0) (he : ∀ x : E, x ^ n = 1) : Finite E := by
  let : NeZero n := ⟨hn⟩
  let : Module (ZMod n) (Additive E) := AddCommGroup.zmodModule (fun x =>
    show n • x = 0 from congrArg Additive.ofMul (he x.toMul))
  have : WellFoundedLT (AddSubgroup (Additive E)) :=
    (Subgroup.toAddSubgroup (G := E)).symm.strictMono.wellFoundedLT
  have : IsArtinian (ZMod n) (Additive E) := Submodule.toAddSubgroup_strictMono.wellFoundedLT
  have : Module.Finite (ZMod n) (Additive E) :=
    ((IsArtinianRing.tfae (ZMod n) (Additive E)).out 3 1).mp this
  have hf : Finite (Additive E) := @Module.finite_of_finite (ZMod n) (Additive E) _ _ _ _ this
  exact hf

private lemma wfOrder [WellFoundedLT (Subgroup G)] (x : G) : orderOf x ≠ 0 := by
  intro hx
  obtain ⟨n, hn, hm⟩ := exists_minimalFor_of_wellFoundedLT (fun n : ℕ => n ≠ 0)
    (fun n => zpowers (x ^ n)) ⟨1, one_ne_zero⟩
  change n ≠ 0 at hn
  have hle : zpowers (x ^ (n * 2)) ≤ zpowers (x ^ n) := by
    rw [pow_mul]; exact zpowers_le.mpr (pow_mem (mem_zpowers _) _)
  obtain ⟨k, hk⟩ := mem_zpowers_iff.mp
    (hm (mul_ne_zero hn (by decide : (2 : ℕ) ≠ 0)) hle (mem_zpowers _))
  have ho : (orderOf x : ℤ) ∣ (n : ℤ) * (2 * k - 1) := by
    rw [orderOf_dvd_iff_zpow_eq_one, mul_sub, mul_one, ← mul_assoc, zpow_sub, zpow_mul, zpow_mul]
    simpa [pow_mul] using congrArg (fun z => z * (x ^ n)⁻¹) hk
  rw [hx, Nat.cast_zero, zero_dvd_iff, mul_eq_zero] at ho
  omega

private lemma rootsComm (E : Type) [CommGroup E] [WellFoundedLT (Subgroup E)] :
    ∃ U : Subgroup E, U.FiniteIndex ∧ Roots U := by
  obtain ⟨U, hu, hmin⟩ := exists_minimalFor_of_wellFoundedLT
    (fun U : Subgroup E => U.FiniteIndex) id
    ⟨⊤, inferInstance⟩
  refine ⟨U, hu, ?_⟩
  intro n hn x hx
  let K := (powMonoidHom (α := U) n).range
  have := wfSub U
  have := wfImg (QuotientGroup.mk'_surjective K)
  have : Finite (U ⧸ K) := boundedFinite n hn (by
    intro y
    obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective K y
    rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    exact ⟨z, rfl⟩)
  have : K.FiniteIndex := finiteIndex_of_finite_quotient
  have hle : K.map U.subtype ≤ U := by rintro _ ⟨z, _, rfl⟩; exact z.2
  obtain ⟨z, ⟨t, rfl⟩, rfl⟩ := hmin (nested_index K) hle hx
  exact ⟨t, t.2, rfl⟩

private lemma finiteCenter (E : Type) [Group E] [IsNilpotent E] [WellFoundedLT (Subgroup E)] :
    (center E).FiniteIndex := by
  revert ‹WellFoundedLT (Subgroup E)›
  apply Group.nilpotent_center_quotient_ind
    (P := fun E _ _ => WellFoundedLT (Subgroup E) → (center E).FiniteIndex) E
  · intro E _ _ _; infer_instance
  · intro E _ _ ih wE
    let f := QuotientGroup.mk' (center E)
    have hf := QuotientGroup.mk'_surjective (center E)
    have := wfImg hf
    let Z := center (E ⧸ center E)
    have hz : Z.FiniteIndex := ih this
    have := wfSub Z
    let : CommGroup Z := { (inferInstance : Group Z) with
      mul_comm := fun x y => Subtype.ext (mem_center_iff.mp y.2 _) }
    obtain ⟨U, hU, rU⟩ := rootsComm Z
    have hm := nested_index U
    have hi : ((U.map Z.subtype).comap f).FiniteIndex := by
      constructor
      rw [index_comap_of_surjective _ hf]; exact index_ne_zero
    apply finiteIndex_of_le (H := (U.map Z.subtype).comap f)
    intro x hx
    obtain ⟨u, hu, he⟩ := hx
    rw [mem_center_iff]
    intro y
    obtain ⟨v, -, hv⟩ := rU _ (wfOrder y) _ hu
    obtain ⟨w, hw⟩ := hf v
    have h : ⁅w, y⁆ ∈ center E := by
      apply (QuotientGroup.eq_one_iff _).mp
      change f ⁅w, y⁆ = 1
      rw [map_commutatorElement, show f w = v from hw, commutatorElement_eq_one_iff_mul_comm]
      exact (mem_center_iff.mp v.2 _).symm
    have hy : Commute (w ^ orderOf y) y := by
      change w ^ orderOf y * y = y * w ^ orderOf y
      have hwc : Commute w ⁅w, y⁆ := mem_center_iff.mp h w
      have hyc : Commute y ⁅w, y⁆ := mem_center_iff.mp h y
      rw [← commutatorElement_eq_one_iff_mul_comm, ← hwc.commutatorElement_pow_left,
        hyc.commutatorElement_pow_right, pow_orderOf_eq_one]
      simp
    have heq : f (w ^ orderOf y) = f x := by
      rw [map_pow, show f w = v from hw]
      exact (congrArg Z.subtype hv).trans he
    have hk : (w ^ orderOf y)⁻¹ * x ∈ center E := QuotientGroup.eq.mp heq
    have cy : Commute ((w ^ orderOf y)⁻¹ * x) y := (mem_center_iff.mp hk y).symm
    simpa using (hy.mul_left cy).symm.eq

private lemma centralPiece (A : Subgroup G) [IsNilpotent A] [WellFoundedLT (Subgroup A)] :
    ∃ C : Subgroup G, C ≤ A ∧ C ≤ centralizer A ∧ (C.subgroupOf A).FiniteIndex ∧ Roots C := by
  have := finiteCenter A
  have := wfSub (center A)
  let : CommGroup (center A) := { (inferInstance : Group (center A)) with
    mul_comm := fun x y => Subtype.ext (mem_center_iff.mp y.2 _) }
  obtain ⟨U, hu, rU⟩ := rootsComm (center A)
  let V := U.map (center A).subtype
  refine ⟨V.map A.subtype, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨x, _, rfl⟩; exact x.2
  · rintro _ ⟨_, ⟨u, _, rfl⟩, rfl⟩
    exact mem_centralizer_iff.mpr fun y hy => congrArg A.subtype (mem_center_iff.mp u.2 ⟨y, hy⟩)
  · unfold Subgroup.subgroupOf; rw [comap_map_eq_self_of_injective A.subtype_injective]
    exact nested_index U
  · rintro n hn _ ⟨_, ⟨u, hu', rfl⟩, rfl⟩
    obtain ⟨v, hv, rfl⟩ := rU n hn u hu'
    exact ⟨v, ⟨_, ⟨v, hv, rfl⟩, rfl⟩, rfl⟩

private lemma Roots.le_divisiblePart {A C : Subgroup G} (rc : Roots C) (ca : C ≤ A) :
    C ≤ divisiblePart A := by
  unfold divisiblePart
  exact le_iSup_of_le C (le_iSup_of_le ca (le_iSup_of_le
    (fun x hx n hn => rc n hn.ne' x hx) le_rfl))

/-! ## Passing to a finite quotient -/

private def Factors (A B : Subgroup G) : Prop := ∀ g : G, ∃ a ∈ A, ∃ b ∈ B, g = a * b

private lemma Factors.swap {A B : Subgroup G} (h : Factors A B) : Factors B A := by
  intro x
  refine (h x⁻¹).elim fun a ha => ?_
  obtain ⟨b, hb, hab⟩ := ha.2
  refine ⟨b⁻¹, inv_mem hb, a⁻¹, inv_mem ha.1, inv_injective ?_⟩
  simpa only [mul_inv_rev, inv_inv] using hab

private lemma finReps {A C : Subgroup G} (fa : (C.subgroupOf A).FiniteIndex) :
    ∃ s : Set G, s.Finite ∧ ∀ a ∈ A, ∃ x ∈ s, x⁻¹ * a ∈ C := by
  classical
  let f (i : A ⧸ C.subgroupOf A) : G := (Quotient.out i : A)
  refine ⟨Set.range f, Set.finite_range f, ?_⟩
  intro a ha
  let i : A ⧸ C.subgroupOf A := ↑(⟨a, ha⟩ : A)
  exact ⟨f i, ⟨i, rfl⟩, (QuotientGroup.eq (s := C.subgroupOf A) (a := Quotient.out i)
    (b := ⟨a, ha⟩)).mp (Quotient.out_eq i)⟩

private lemma finCosets (K : Subgroup G) {s : Set G} (hs : s.Finite)
    (h : ∀ a, ∃ x ∈ s, x⁻¹ * a ∈ K) : K.FiniteIndex := by
  have : Set.univ ⊆ (fun x : G => (↑x : G ⧸ K)) '' s := by
    intro y _
    obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective y
    obtain ⟨z, hz, e⟩ := h x
    exact ⟨z, hz, (QuotientGroup.eq.mpr e).trans hx⟩
  exact finiteIndex_iff_finite_quotient.mpr (Set.finite_univ_iff.mp ((hs.image _).subset this))

private lemma finLeft {A B C K : Subgroup G} (fac : Factors A B) (fa : (C.subgroupOf A).FiniteIndex)
    (hc : C ≤ K) (hb : B ≤ K) : K.FiniteIndex := by
  obtain ⟨s, hs, h⟩ := finReps fa
  apply finCosets K hs
  intro g
  obtain ⟨a, ha, b, hb', rfl⟩ := fac g
  obtain ⟨x, hx, he⟩ := h a ha
  exact ⟨x, hx, by rw [← mul_assoc]; exact K.mul_mem (hc he) (hb hb')⟩

private lemma roots_le {C K : Subgroup G} (rc : Roots C) [K.Normal] [K.FiniteIndex] : C ≤ K := by
  intro x hx
  exact (rc K.index index_ne_zero x hx).elim fun z hz => hz.2 ▸ K.pow_index_mem z

private lemma reduceFinite {A B C D : Subgroup G} (fac : Factors A B)
    [IsNilpotent A] [IsNilpotent B]
    (cb : C ≤ centralizer A) (fa : (C.subgroupOf A).FiniteIndex) (rc : Roots C)
    (db : D ≤ centralizer B) (fb : (D.subgroupOf B).FiniteIndex) (rd : Roots D)
    (hc : C ≤ centralizer (D : Set G)) : Group.IsSolvable G := by
  have h1 := finLeft fac fa hc (le_centralizer_iff.mp db)
  have h2 := finLeft fac.swap fb (le_centralizer_iff.mp hc) (le_centralizer_iff.mp cb)
  -- The centre of this core contains both divisible pieces, so has finite index.
  let K := (centralizer (C : Set G) ⊓ centralizer (D : Set G)).normalCore
  have hn : K.Normal := inferInstance
  have hi : K.FiniteIndex := inferInstance
  let N := K ⊓ centralizer (K : Set G)
  have hN : N.Normal := inferInstance
  have cn : C ≤ N := le_inf (roots_le rc) (le_centralizer_iff.mp
    ((normalCore_le _).trans inf_le_left))
  have dn : D ≤ N := le_inf (roots_le rd) (le_centralizer_iff.mp
    ((normalCore_le _).trans inf_le_right))
  have hfin : N.FiniteIndex := by
    obtain ⟨s, hs, hs'⟩ := finReps fa
    obtain ⟨t, ht, ht'⟩ := finReps fb
    apply finCosets N (hs.mul ht)
    intro g
    obtain ⟨a, ha, b, hb', rfl⟩ := fac g
    obtain ⟨x, hx, ex⟩ := hs' a ha
    obtain ⟨y, hy, ey⟩ := ht' b hb'
    refine ⟨x * y, Set.mul_mem_mul hx hy, ?_⟩
    convert N.mul_mem (hN.conj_mem _ (cn ex) y⁻¹) (dn ey) using 1
    group
  apply (Group.isSolvable_iff_subgroup_quotient N).mpr
  refine ⟨Group.isSolvable_of_comm fun a b =>
    Subtype.ext (mem_centralizer_iff.mp b.2.2 _ a.2.1), ?_⟩
  let f := QuotientGroup.mk' N
  apply KegelWielandt.isSolvable_of_isNilpotent (A := A.map f) (B := B.map f)
  · exact Group.nilpotent_of_surjective _ (f.subgroupMap_surjective A)
  · exact Group.nilpotent_of_surjective _ (f.subgroupMap_surjective B)
  intro y
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N y
  obtain ⟨a, ha, b, hb, rfl⟩ := fac g
  exact ⟨f a, ⟨a, ha, rfl⟩, f b, ⟨b, hb, rfl⟩, map_mul f _ _⟩

@[expose] public section

/-- Kourovka 2.69(a) (N. F. Sesekin): if a group `G = AB` is the product of two nilpotent
subgroups `A`, `B` satisfying the minimum condition on subgroups, then `G` is soluble. -/
def productNilpotentMinimalConditionSoluble : Prop :=
  ∀ (G : Type) [Group G] (A B : Subgroup G), Group.IsNilpotent A → Group.IsNilpotent B →
    WellFoundedLT (Subgroup A) → WellFoundedLT (Subgroup B) →
    (∀ g : G, ∃ a ∈ A, ∃ b ∈ B, g = a * b) → Group.IsSolvable G

/--
Resolved true: the Kourovka Archive records that both parts of 2.69 are proved (Chernikov, 1980);
this is part (a), solubility of `G`. Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved
Problems in Group Theory: The Kourovka Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of
Solved Problems, Problem 2.69 (N. F. Sesekin); resolution: N. S. Chernikov, Soviet Math. Dokl. 21
(1980), 701-703, Kourovka Archive, Problem 2.69: both parts are proved (Chernikov),
https://arxiv.org/abs/1401.0300v49.
-/
public theorem productNilpotentMinimalConditionSoluble_holds :
    productNilpotentMinimalConditionSoluble := by
  intro G _ A B hA hB wA wB fac
  obtain ⟨C, ca, cb, fa, rc⟩ := centralPiece A
  obtain ⟨D, da, db, fb, rd⟩ := centralPiece B
  apply reduceFinite fac cb fa rc db fb rd
  intro x hx
  refine mem_centralizer_iff.mpr fun y hy => ?_
  exact (productNilpotentMinimalConditionDivisiblePartsCommute_holds G A B hA hB wA wB fac
    x (rc.le_divisiblePart ca hx) y (rd.le_divisiblePart da hy)).symm

end

end MathlibExt.GroupTheory.ProductNilpotentMinimalConditionKourovka2Problem69Wanted

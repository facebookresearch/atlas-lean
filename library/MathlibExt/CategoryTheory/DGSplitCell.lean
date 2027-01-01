/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.PerfectDGModuleModels

/-!
# Splitting twisted cells over a von Neumann regular ring

Suppose that every map between objects of a DG category is concentrated in degree zero and has an
inner inverse, as for the one-object DG category of a von Neumann regular commutative ring. Then
every twisted object on finite sums of shifts is a retract, in the homotopy category, of the
untwisted object on the same sum.
-/

public section

open CategoryTheory MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.PerfectDGModuleModels
open DGAdditiveClosure DGHomotopyCategory

set_option backward.isDefEq.respectTransparency false

namespace MathlibExt.CategoryTheory.DGSplitCell

universe u v

section InnerInverse

variable {k : Type u} [CommRing k] {C : Type v} [DGCategory k C] {X Y Z : C}

-- A degree-one map with an inner inverse of degree minus one.
private def HasInnerInverse (k : Type u) [CommRing k] {C : Type v} [DGCategory k C] {X Y : C}
    (f : DGHom k 1 X Y) : Prop :=
  ∃ g : DGHom k (-1) Y X, dgComp k (dgComp k f g (add_neg_cancel 1)) f (zero_add 1) = f

private lemma sub_dgComp {i j n : ℤ} (a b : DGHom k i X Y) (c : DGHom k j Y Z) (e : i + j = n) :
    dgComp k (a - b) c e = dgComp k a c e - dgComp k b c e := by
  simp only [sub_eq_add_neg, add_dgComp, neg_dgComp]

private lemma dgComp_sub {i j n : ℤ} (a : DGHom k i X Y) (b c : DGHom k j Y Z) (e : i + j = n) :
    dgComp k a (b - c) e = dgComp k a b e - dgComp k a c e := by
  simp only [sub_eq_add_neg, dgComp_add, dgComp_neg]

-- If the defect `f - f g f` has an inner inverse, so does `f`.
private lemma hasInnerInverse_of_sub (f : DGHom k 1 X Y) (g : DGHom k (-1) Y X)
    (h : HasInnerInverse k (f - dgComp k (dgComp k f g (add_neg_cancel 1)) f (zero_add 1))) :
    HasInnerInverse k f := by
  obtain ⟨t, ht⟩ := h
  let u := dgId k Y - dgComp k g f (neg_add_cancel 1)
  let v := dgId k X - dgComp k f g (add_neg_cancel 1)
  have hu : dgComp k f u (add_zero 1) =
      f - dgComp k (dgComp k f g (add_neg_cancel 1)) f (zero_add 1) := by
    rw [show u = _ from rfl, dgComp_sub, dgComp_dgId, dgComp_assoc k f g f (add_neg_cancel 1)
      (neg_add_cancel 1) (by decide : (1 : ℤ) + -1 + 1 = 1)]
  have hv : dgComp k v f (zero_add 1) =
      f - dgComp k (dgComp k f g (add_neg_cancel 1)) f (zero_add 1) := by
    unfold v
    rw [sub_dgComp, dgId_dgComp]
  refine ⟨g + dgComp k (dgComp k u t (zero_add _)) v (add_zero _), ?_⟩
  rw [dgComp_add, add_dgComp,
    ← dgComp_assoc k f _ v (add_neg_cancel 1) (add_zero _) (by decide : (1 : ℤ) + -1 + 0 = 0),
    ← dgComp_assoc k f u t (add_zero _) (zero_add _) (by decide : (1 : ℤ) + 0 + -1 = 0),
    dgComp_assoc k _ v f (zero_add 0) (zero_add 1) (by decide : (0 : ℤ) + 0 + 1 = 1), hu, hv, ht]
  abel

open DGAdditiveClosure

private lemma hasInnerInverse_of_target {A : DGAdditiveClosure C} {B : DGAdditiveClosure C}
    (ok : ∀ j : B.ι, ∀ a : DGHom k 1 A ((embedding k).obj (B.X j)), HasInnerInverse k a)
    (f : DGHom k 1 A B) : HasInnerInverse k f := by
  classical
  suffices H : ∀ (S : Finset B.ι) (a : DGHom k 1 A B),
      (∀ j ∉ S, dgComp k a (proj k B j) (add_zero _) = 0) → HasInnerInverse k a from
    H Finset.univ f (by simp)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro a ha
    have az : a = 0 := by
      calc
        a = dgComp k a (∑ j, dgComp k (proj k B j) (single k B j) (zero_add 0)) (add_zero 1) := by
          rw [sum_dgComp_proj_single, dgComp_dgId]
        _ = 0 := by
          rw [dgComp_sum]
          apply Finset.sum_eq_zero
          intro j _
          rw [← dgComp_assoc k a _ _ (add_zero 1) (zero_add 0) (by decide : (1 : ℤ) + 0 + 0 = 1),
            ha j (by simp), zero_dgComp]
    exact ⟨0, by rw [dgComp_zero, zero_dgComp, az]⟩
  | @insert j S hj ih =>
    intro a ha
    obtain ⟨b, hb⟩ := ok j (dgComp k a (proj k B j) (add_zero _))
    apply hasInnerInverse_of_sub a (dgComp k (proj k B j) b (zero_add _))
    apply ih
    intro l hl
    rw [sub_dgComp, dgComp_assoc k _ a _ (zero_add 1) (add_zero 1)
      (by decide : (0 : ℤ) + 1 + 0 = 1)]
    by_cases he : l = j
    · subst l
      rw [← dgComp_assoc k a _ b (add_zero 1) (zero_add _) (by decide : (1 : ℤ) + 0 + -1 = 0),
        hb, sub_self]
    · rw [ha l (by simp [he, hl]), dgComp_zero, sub_self]

private lemma hasInnerInverse_of_source {A B : DGAdditiveClosure C}
    (ok : ∀ i : A.ι, ∀ a : DGHom k 1 ((embedding k).obj (A.X i)) B, HasInnerInverse k a)
    (f : DGHom k 1 A B) : HasInnerInverse k f := by
  classical
  suffices H : ∀ (S : Finset A.ι) (a : DGHom k 1 A B),
      (∀ i ∉ S, dgComp k (single k A i) a (zero_add _) = 0) → HasInnerInverse k a from
    H Finset.univ f (by simp)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro a ha
    have az : a = 0 := by
      calc
        a = dgComp k (∑ i, dgComp k (proj k A i) (single k A i) (zero_add 0)) a (zero_add 1) := by
          rw [sum_dgComp_proj_single, dgId_dgComp]
        _ = 0 := by
          rw [sum_dgComp]
          apply Finset.sum_eq_zero
          intro i _
          rw [dgComp_assoc k _ _ a (zero_add 0) (zero_add 1) (by decide : (0 : ℤ) + 0 + 1 = 1),
            ha i (by simp), dgComp_zero]
    exact ⟨0, by rw [dgComp_zero, zero_dgComp, az]⟩
  | @insert i S hi ih =>
    intro a ha
    obtain ⟨b, hb⟩ := ok i (dgComp k (single k A i) a (zero_add _))
    apply hasInnerInverse_of_sub a (dgComp k b (single k A i) (add_zero _))
    apply ih
    intro l hl
    rw [dgComp_sub,
      ← dgComp_assoc k _ _ a (zero_add 0) (zero_add 1) (by decide : (0 : ℤ) + 0 + 1 = 1),
      ← dgComp_assoc k _ a _ (zero_add 1) (add_neg_cancel 1) (by decide : (0 : ℤ) + 1 + -1 = 0)]
    by_cases he : l = i
    · subst l
      rw [← dgComp_assoc k _ b _ (add_neg_cancel 1) (add_zero _) (by decide : (1 : ℤ) + -1 + 0 = 0),
        dgComp_assoc k _ (single k A i) a (zero_add 0) (zero_add 1)
          (by decide : (0 : ℤ) + 0 + 1 = 1), hb, sub_self]
    · rw [ha l (by simp [he, hl]), zero_dgComp, zero_dgComp, sub_self]

private lemma hasInnerInverse_additiveClosure (A B : DGAdditiveClosure C)
    (ok : ∀ X Y : C, ∀ a : DGHom k 1 X Y, HasInnerInverse k a) (f : DGHom k 1 A B) :
    HasInnerInverse k f := by
  apply hasInnerInverse_of_source _ f
  intro i a
  apply hasInnerInverse_of_target _ a
  intro j b
  obtain ⟨v, rfl⟩ := (embeddingHomEquiv k (A.X i) (B.X j) 1).surjective b
  obtain ⟨u, hu⟩ := ok _ _ v
  exact ⟨embeddingHomEquiv k _ _ _ u, by rw [← embeddingHomEquiv_dgComp,
    ← embeddingHomEquiv_dgComp, hu]⟩

end InnerInverse

/-- Maps vanish outside degree zero, and each degree-zero map has a degree-zero inner inverse. -/
structure IsDiscreteRegular (k : Type u) [CommRing k] (C : Type v) [DGCategory k C] : Prop where
  /-- Every homogeneous map of nonzero degree is zero. -/
  eq_zero : ∀ (X Y : C) (i : ℤ), i ≠ 0 → ∀ a : DGHom k i X Y, a = 0
  /-- Every degree-zero map `a` has a degree-zero map `b` with `a b a = a`. -/
  inner : ∀ (X Y : C) (a : DGHom k 0 X Y), ∃ b : DGHom k 0 Y X,
    dgComp k (dgComp k a b (zero_add 0)) a (zero_add 0) = a

section DiscreteRegular

variable {k : Type u} [CommRing k] {D : Type v} [DGCategory k D] (H : IsDiscreteRegular k D)
include H

private lemma inner_aux (X Y : D) (m n t : ℤ) (hm : m = 0) (hn : n = 0) (ht : t = 0)
    (a : DGHom k m X Y) : ∃ b : DGHom k n Y X,
      dgComp k (dgComp k a b (by omega : m + n = t)) a (by omega : t + m = m) = a := by
  subst m n t
  exact H.inner X Y a

private lemma hasInnerInverse_shiftClosure (X Y : DGShiftClosure D) (a : DGHom k 1 X Y) :
    HasInnerInverse k a := by
  by_cases h : 1 + (Y.shift - X.shift) = 0
  · have h' : -1 + (X.shift - Y.shift) = 0 := by omega
    obtain ⟨b, hb⟩ := inner_aux H _ _ _ _ (0 + (X.shift - X.shift)) h h' (by omega)
      (DGShiftClosure.dgHomEquiv k X Y 1 a)
    refine ⟨(DGShiftClosure.dgHomEquiv k Y X (-1)).symm b, ?_⟩
    apply (DGShiftClosure.dgHomEquiv k X Y 1).injective
    rw [DGShiftClosure.dgHomEquiv_dgComp, DGShiftClosure.dgHomEquiv_dgComp,
      LinearEquiv.apply_symm_apply]
    simp only [sub_self, add_zero, mul_zero, Int.negOnePow_zero, one_smul,
      show (X.shift - Y.shift) * (1 + (Y.shift - X.shift)) = 0 by rw [h, mul_zero]]
    exact hb
  · have ha : a = 0 := (DGShiftClosure.dgHomEquiv k X Y 1).map_eq_zero_iff.mp (H.eq_zero _ _ _ h _)
    exact ⟨0, by rw [ha, zero_dgComp, zero_dgComp]⟩

private lemma dgDifferential_eq_zero {A B : DGAdditiveClosure (DGShiftClosure D)} (n : ℤ)
    (f : DGHom k n A B) : dgDifferential k n f = 0 := by
  apply DGAdditiveClosure.dgHom_ext k
  intro i j
  rw [dgHomEquiv_dgDifferential, map_zero]
  apply (DGShiftClosure.dgHomEquiv k _ _ _).injective
  simp only [DGShiftClosure.dgHomEquiv_dgDifferential, Pi.zero_apply, map_zero]
  by_cases h : n + 1 + ((B.X j).shift - (A.X i).shift) = 0
  · rw [H.eq_zero (A.X i).obj (B.X j).obj (n + ((B.X j).shift - (A.X i).shift)) (by omega)
      (DGShiftClosure.dgHomEquiv k (A.X i) (B.X j) n (dgHomEquiv k A B n f i j)),
      map_zero, smul_zero]
  · exact H.eq_zero _ _ _ h _
end DiscreteRegular

/-- If `D` satisfies `IsDiscreteRegular`, every twisted cell is a retract, in the homotopy category,
of the cell with the same summands and zero twist. -/
lemma nonempty_retract_ofObj {k : Type u} [CommRing k] {D : DGCat k} (H : IsDiscreteRegular k D)
    (X : TwistedCells D) :
    Nonempty (Retract (of k X) (of k (DGTwistedObject.ofObj k X.obj))) := by
  let Y : TwistedCells D := DGTwistedObject.ofObj k X.obj
  let d := X.twist
  have d2 : dgComp k d d rfl = 0 := X.dgDifferential_twist.symm.trans (dgDifferential_eq_zero H _ _)
  obtain ⟨g, hg⟩ := hasInnerInverse_additiveClosure _ _ (hasInnerInverse_shiftClosure H) d
  let e := dgId k X.obj - dgComp k d g (add_neg_cancel 1) -
    dgComp k g d (neg_add_cancel 1)
  have de : dgComp k d e (add_zero 1) = 0 := by
    unfold e
    rw [dgComp_sub, dgComp_sub, dgComp_dgId,
      ← dgComp_assoc k d d g rfl (add_neg_cancel 1) (by decide : (1 : ℤ) + 1 + -1 = 1),
      d2, zero_dgComp, sub_zero,
      ← dgComp_assoc k d g d (add_neg_cancel 1) (neg_add_cancel 1)
        (by decide : (1 : ℤ) + -1 + 1 = 1), hg, sub_self]
  have ed : dgComp k e d (zero_add 1) = 0 := by
    unfold e
    rw [sub_dgComp, sub_dgComp, dgId_dgComp, hg, sub_self,
      dgComp_assoc k g d d (neg_add_cancel 1) rfl
        (by decide : (-1 : ℤ) + 1 + 1 = 1), d2, dgComp_zero, sub_self]
  let i : DGHom k 0 X Y := (DGTwistedObject.dgHomEquiv k X Y 0).symm e
  let r : DGHom k 0 Y X := (DGTwistedObject.dgHomEquiv k Y X 0).symm e
  let a : DGHom k 0 X X := (DGTwistedObject.dgHomEquiv k X X 0).symm e
  have hi : i ∈ dgCycles k X Y := by
    apply (mem_dgCycles k).mpr
    apply (DGTwistedObject.dgHomEquiv k X Y 1).injective
    change DGTwistedObject.dgHomEquiv k X Y (0 + 1) (dgDifferential k 0
      ((DGTwistedObject.dgHomEquiv k X Y 0).symm e)) = _
    rw [DGTwistedObject.dgHomEquiv_dgDifferential, LinearEquiv.apply_symm_apply,
      dgDifferential_eq_zero H, show Y.twist = 0 from rfl, dgComp_zero, smul_zero,
      show X.twist = d from rfl, de, map_zero]
    rw [add_zero (0 : DGHom k 1 X.obj X.obj), sub_self]
  have hr : r ∈ dgCycles k Y X := by
    apply (mem_dgCycles k).mpr
    apply (DGTwistedObject.dgHomEquiv k Y X 1).injective
    change DGTwistedObject.dgHomEquiv k Y X (0 + 1) (dgDifferential k 0
      ((DGTwistedObject.dgHomEquiv k Y X 0).symm e)) = _
    rw [DGTwistedObject.dgHomEquiv_dgDifferential, LinearEquiv.apply_symm_apply,
      dgDifferential_eq_zero H, show Y.twist = 0 from rfl, zero_dgComp,
      show X.twist = d from rfl, ed, smul_zero, map_zero]
    abel
  have ha : a - dgId k X ∈ dgBoundaries k X X := by
    refine (mem_dgBoundaries k).mpr ⟨(DGTwistedObject.dgHomEquiv k X X (-1)).symm g, ?_⟩
    change dgDifferential k (-1) ((DGTwistedObject.dgHomEquiv k X X (-1)).symm g) =
      (DGTwistedObject.dgHomEquiv k X X 0).symm e - dgId k X
    apply (DGTwistedObject.dgHomEquiv k X X (-1 + 1)).injective
    rw [DGTwistedObject.dgHomEquiv_dgDifferential, LinearEquiv.apply_symm_apply,
      dgDifferential_eq_zero H]
    change _ = DGTwistedObject.dgHomEquiv k X X 0 _
    rw [map_sub, LinearEquiv.apply_symm_apply, DGTwistedObject.dgHomEquiv_dgId,
      show X.twist = d from rfl, show (-1 : ℤ).negOnePow = -1 by decide, Units.neg_smul, one_smul]
    unfold e
    abel
  have ha' : a ∈ dgCycles k X X := by
    simpa using (dgCycles k X X).add_mem (dgBoundaries_le_dgCycles k X X ha)
      ((mem_dgCycles k).mpr (dgDifferential_dgId k X))
  have hid : homOf k a ha' = 𝟙 (of k X) := by
    rw [← homOf_dgId, homOf_eq_iff]; exact ha
  have he : dgCompZero k i r = dgCompZero k a a := by
    rw [dgCompZero_def, dgCompZero_def]
    apply (DGTwistedObject.dgHomEquiv k X X 0).injective
    rw [DGTwistedObject.dgHomEquiv_dgComp, DGTwistedObject.dgHomEquiv_dgComp]
    simp only [i, r, a, Y, LinearEquiv.apply_symm_apply]
  refine ⟨⟨homOf k i hi, homOf k r hr, ?_⟩⟩
  calc
    _ = homOf k a ha' ≫ homOf k a ha' := by
      rw [homOf_comp, homOf_comp]
      exact (homOf_eq_iff k _ _).mpr (by rw [he, sub_self]; exact Submodule.zero_mem _)
    _ = _ := by rw [hid, Category.id_comp]

end MathlibExt.CategoryTheory.DGSplitCell

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.Embedding.TruncGEHomology
public import MathlibExt.Algebra.Homology.HomologicalComplex.SplittingLeftHomology

/-!
# Splittings of good lower truncations

The target of a retained differential is beyond the boundary of the
embedding. The projection onto the good truncation is an isomorphism in
that degree. Its inverse and the original splitting give an inverse for
the truncated differential, using that the source projection is epic.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace HomologicalComplex.Splitting

variable {C : Type*} [Category* C] [HasZeroMorphisms C] [HasZeroObject C]
  {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
  {K : HomologicalComplex C c'} [∀ i, K.HasHomology i]

/-- A splitting descends to the canonical good lower truncation. -/
def truncGE (s : Splitting K) (e : c.Embedding c') [e.IsTruncGE] :
    Splitting (K.truncGE e) := by
  classical
  let π := K.πTruncGE e
  refine Splitting.ofEdgewise ?_
  intro a b hab
  by_cases ha : ∃ i, e.f i = a
  · obtain ⟨i, rfl⟩ := ha
    obtain ⟨j, rfl⟩ := e.mem_next hab
    have hj : ¬ e.BoundaryGE j := e.not_boundaryGE_next ((e.rel_iff i j).1 hab)
    let a := e.f i
    let b := e.f j
    letI : IsIso (π.f b) := by
      exact (e.isIso_liftExtend_f_iff (K := K) (L := K.truncGE' e)
        (K.restrictionToTruncGE' e) (K.restrictionToTruncGE'_hasLift e)
        (i := j) (i' := e.f j) rfl).2 (K.isIso_restrictionToTruncGE' e j hj)
    letI : Epi (π.f a) := by
      dsimp only [π]
      infer_instance
    let t : (K.truncGE e).X b ⟶ (K.truncGE e).X a :=
      inv (π.f b) ≫ s.hom b a ≫ π.f a
    have hπ : π.f a ≫ (K.truncGE e).d a b = K.d a b ≫ π.f b := π.comm a b
    refine ⟨t, ?_⟩
    change (K.truncGE e).d a b ≫ t ≫ (K.truncGE e).d a b = (K.truncGE e).d a b
    apply (cancel_epi (π.f a)).1
    calc
      π.f a ≫ (K.truncGE e).d a b ≫ t ≫ (K.truncGE e).d a b
          = (K.d a b ≫ π.f b) ≫ t ≫ (K.truncGE e).d a b := by
            rw [← Category.assoc, hπ]
      _ = K.d a b ≫ s.hom b a ≫ (π.f a ≫ (K.truncGE e).d a b) := by
            simp only [t, Category.assoc, IsIso.hom_inv_id_assoc]
      _ = (K.d a b ≫ s.hom b a ≫ K.d a b) ≫ π.f b := by
            rw [hπ]
            simp only [Category.assoc]
      _ = π.f a ≫ (K.truncGE e).d a b := by rw [s.d_h_d, hπ]
  · have hzero := (K.truncGE e).isZero_X_of_isStrictlySupported e a
      (fun i hi => ha ⟨i, hi⟩)
    have hd : (K.truncGE e).d a b = 0 := hzero.eq_of_src _ _
    exact ⟨0, by simp only [hd, zero_comp]⟩

end HomologicalComplex.Splitting

namespace HomologicalComplex.Splitting

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [HasZeroObject C] [CategoryWithHomology C] [CategoryWithHomology D]
  {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
  {K : HomologicalComplex C c'}

/-- The actual truncation projection retains its quasi-isomorphism after an additive functor. -/
theorem quasiIsoAt_map_πTruncGE (s : Splitting K) (F : C ⥤ D) [F.Additive]
    (e : c.Embedding c') [e.IsTruncGE] {i : ι} {j : ι'} (hj : e.f i = j) :
    QuasiIsoAt ((F.mapHomologicalComplex c').map (K.πTruncGE e)) j :=
  s.quasiIsoAt_map_of_splittings (s.truncGE e) F (K.πTruncGE e) j
    (K.quasiIsoAt_πTruncGE e hj)

end HomologicalComplex.Splitting

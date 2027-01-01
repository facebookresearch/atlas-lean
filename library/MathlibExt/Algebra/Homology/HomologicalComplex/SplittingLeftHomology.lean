/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomologicalComplex.SplitHomologyFunctor
public import MathlibExt.CategoryTheory.Preadditive.GeneralizedInversePreservation
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
public import Mathlib.Algebra.Homology.QuasiIso

/-!
# Additive preservation of left homology of a split complex

The generalized inverse of the incoming differential restricts to one
of its lift to cycles. Together with the inverse of the outgoing
differential this gives local preservation of the native left homology.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]

/-- Generalized inverses of the two differentials give local left-homology preservation. -/
theorem preservesLeftHomologyOf_of_generalizedInverses
    (F : C ⥤ D) [F.Additive] (S : ShortComplex C)
    (r : S.X₂ ⟶ S.X₁) (t : S.X₃ ⟶ S.X₂)
    (hfrf : S.f ≫ r ≫ S.f = S.f) (hgtg : S.g ≫ t ≫ S.g = S.g) :
    F.PreservesLeftHomologyOf S := by
  refine ⟨fun h => ?_⟩
  have hf' : h.f' ≫ (h.i ≫ r) ≫ h.f' = h.f' := by
    apply (cancel_mono h.i).1
    calc
      (h.f' ≫ (h.i ≫ r) ≫ h.f') ≫ h.i =
          (h.f' ≫ h.i) ≫ r ≫ (h.f' ≫ h.i) := by simp only [Category.assoc]
      _ = S.f ≫ r ≫ S.f := by simp only [h.f'_i]
      _ = S.f := hfrf
      _ = h.f' ≫ h.i := h.f'_i.symm
  exact
    { g := F.preservesKernel_of_generalizedInverse S.g t hgtg
      f' := F.preservesCokernel_of_generalizedInverse h.f' (h.i ≫ r) hf' }

end CategoryTheory.Functor

namespace HomologicalComplex.Splitting

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  {ι : Type*} {c : ComplexShape ι} {K L : HomologicalComplex C c}

/-- An additive functor retains a quasi-isomorphism at a degree of two split complexes. -/
theorem quasiIsoAt_map_of_splittings [CategoryWithHomology C] [CategoryWithHomology D]
    (s : Splitting K) (t : Splitting L) (F : C ⥤ D) [F.Additive]
    (φ : K ⟶ L) (i : ι) (hφ : QuasiIsoAt φ i) :
    QuasiIsoAt ((F.mapHomologicalComplex c).map φ) i := by
  letI : F.PreservesLeftHomologyOf (K.sc i) := s.preservesLeftHomologyOf F i
  letI : F.PreservesLeftHomologyOf (L.sc i) := t.preservesLeftHomologyOf F i
  letI : ShortComplex.QuasiIso ((shortComplexFunctor C c i).map φ) :=
    (quasiIsoAt_iff φ i).1 hφ
  apply (quasiIsoAt_iff _ _).2
  change ShortComplex.QuasiIso (F.mapShortComplex.map ((shortComplexFunctor C c i).map φ))
  exact ShortComplex.quasiIso_map_of_preservesLeftHomology
    (F := F) (φ := (shortComplexFunctor C c i).map φ)

end HomologicalComplex.Splitting

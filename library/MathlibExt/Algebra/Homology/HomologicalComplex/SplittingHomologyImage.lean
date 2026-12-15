/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomologicalComplex.SplittingProjection
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.CategoryTheory.Limits.Shapes.Images

/-!
# The homology image of a split complex

The normalized native splitting gives the chain endomorphism
`id - (dh + hd)`. It annihilates all differentials and is idempotent.
Its actual image in the abelian category of complexes has zero
differential and is homotopy equivalent to the original complex.
No degree bound or product hypothesis enters this construction.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace HomologicalComplex.Splitting

variable {C : Type u} [Category.{v} C] {I : Type w} {c : ComplexShape I}

section Image

variable [Abelian C] {K : HomologicalComplex C c}

/-- The actual native image of the chain projector, without a chosen replacement complex. -/
def homologyImageModel (s : Splitting K) : HomologicalComplex C c :=
  image s.normalizedHomologyProjector

/-- Its differential is zero, as read through the original image factorization. -/
theorem homologyImageModel_d (s : Splitting K) (i j : I) :
    (homologyImageModel s).d i j = 0 := by
  let e : K ⟶ homologyImageModel s := factorThruImage s.normalizedHomologyProjector
  let m : homologyImageModel s ⟶ K := image.ι s.normalizedHomologyProjector
  have : Epi e := inferInstanceAs (Epi (factorThruImage s.normalizedHomologyProjector))
  have : Mono m := inferInstanceAs (Mono (image.ι s.normalizedHomologyProjector))
  have : Epi (e.f i) := inferInstance
  have : Mono (m.f j) := inferInstance
  have hfac : e.f j ≫ m.f j = s.normalizedHomologyProjector.f j :=
    HomologicalComplex.congr_hom (image.fac s.normalizedHomologyProjector) j
  apply (cancel_epi (e.f i)).mp
  apply (cancel_mono (m.f j)).mp
  simp only [comp_zero, zero_comp]
  rw [e.comm i j, Category.assoc, hfac]
  change K.d i j ≫ s.normalizedHomologyProjectorComponent j = 0
  exact s.d_normalizedHomologyProjectorComponent i j

private theorem homologyImage_inv_hom (s : Splitting K) :
    image.ι s.normalizedHomologyProjector ≫ factorThruImage s.normalizedHomologyProjector =
      𝟙 (homologyImageModel s) := by
  let e : K ⟶ homologyImageModel s := factorThruImage s.normalizedHomologyProjector
  let m : homologyImageModel s ⟶ K := image.ι s.normalizedHomologyProjector
  change m ≫ e = 𝟙 _
  have : Epi e := inferInstanceAs (Epi (factorThruImage s.normalizedHomologyProjector))
  have : Mono m := inferInstanceAs (Mono (image.ι s.normalizedHomologyProjector))
  have hfac : e ≫ m = s.normalizedHomologyProjector := image.fac s.normalizedHomologyProjector
  apply (cancel_epi e).mp
  apply (cancel_mono m).mp
  calc
    _ = (e ≫ m) ≫ (e ≫ m) := by simp only [Category.assoc]
    _ = s.normalizedHomologyProjector ≫ s.normalizedHomologyProjector := by rw [hfac]
    _ = s.normalizedHomologyProjector := s.normalizedHomologyProjector_idempotent
    _ = (e ≫ 𝟙 _) ≫ m := by rw [Category.comp_id, hfac]

/-- The original projector factorization gives an earned native homotopy equivalence. -/
def homologyImageEquiv (s : Splitting K) : HomotopyEquiv K (homologyImageModel s) where
  hom := factorThruImage s.normalizedHomologyProjector
  inv := image.ι s.normalizedHomologyProjector
  homotopyHomInvId :=
    (Homotopy.ofEq (image.fac s.normalizedHomologyProjector)).trans
      s.homotopyIdNormalizedHomologyProjector.symm
  homotopyInvHomId := Homotopy.ofEq (by exact homologyImage_inv_hom s)

end Image

end HomologicalComplex.Splitting

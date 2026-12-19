/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Quotient.FilteredCompositionResidualColimits
public import MathlibExt.LinearAlgebra.Quotient.FilteredCompositionCokernelElements
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits

/-!
# Eventual representatives in filtered residual colimits

If the forgetful functor preserves a filtered colimit of the original
chosen-cokernel diagram, every colimit element is represented by an original
preimage class. Such a class becomes zero exactly when its transported
representative belongs to the residual denominator at a later filtration
level. The preservation hypothesis concerns this selected diagram; the
module, scalar and indexing universes are independent.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe uR uM uN uP uI

namespace LinearMap

variable {R : Type uR} [Ring R]
  {M : Type uM} [AddCommGroup M] [Module R M]
  {N : Type uN} [AddCommGroup N] [Module R N]
  {P : Type uP} [AddCommGroup P] [Module R P]
  (f : M →ₗ[R] N) (g : N →ₗ[R] P)
  {I : Type uI} [Preorder I] [IsFiltered I]
  (F : I → Submodule R M) (G : I → Submodule R N) (H : I → Submodule R P)
  (mF : Monotone F) (mG : Monotone G) (mH : Monotone H)
  (hsource : ∀ i, F i ≤ (G i).comap f) (hcomp : ∀ i, G i ≤ (H i).comap g)

local notation "Q" => f.compositionCokernelDiagram g F G H mF mG mH hcomp

variable [HasColimit Q] [PreservesColimit Q (forget (ModuleCat.{uM} R))]

omit [IsFiltered I] in
include hsource in
/-- Every element of the filtered colimit has an original preimage representative. -/
theorem compositionCokernel_colimit_exists_representative (z : colimit Q) :
    ∃ (i : I) (x : (H i).comap (g.comp f)),
      colimit.ι Q i
        ((cokernel.π (ModuleCat.ofHom
          (f.compositionObstructionMap g (F i) (G i) (H i) (hcomp i)))).hom
          (Submodule.Quotient.mk x)) = z := by
  obtain ⟨i, y, hy⟩ := Concrete.colimit_exists_rep Q z
  obtain ⟨x, hx⟩ := f.compositionCokernel_exists_representative g
    (F i) (G i) (H i) (hsource i) (hcomp i) y
  refine ⟨i, x, ?_⟩
  rw [hx]
  exact hy

include hsource in
/-- A filtered colimit class is zero exactly when a later denominator
contains its representative. -/
theorem compositionCokernel_colimit_mk_eq_zero_iff
    (i : I) (x : (H i).comap (g.comp f)) :
    colimit.ι Q i
        ((cokernel.π (ModuleCat.ofHom
          (f.compositionObstructionMap g (F i) (G i) (H i) (hcomp i)))).hom
          (Submodule.Quotient.mk x)) = 0 ↔
      ∃ (j : I) (h : i ≤ j),
        ((f.compositionLevelSquare g F G H mF mG mH h).compositeSquare.preimageMap x : M) ∈
          (G j).comap f ⊔ (F j ⊔ (g.comp f).ker) := by
  constructor
  · intro hx
    let y : Q.obj i :=
      (cokernel.π (ModuleCat.ofHom
        (f.compositionObstructionMap g (F i) (G i) (H i) (hcomp i)))).hom
        (Submodule.Quotient.mk x)
    have h0 : colimit.ι Q i y = colimit.ι Q i 0 := by simpa only [map_zero] using hx
    obtain ⟨j, u, v, hu⟩ :=
      (Concrete.colimit_rep_eq_iff_exists Q y (0 : Q.obj i)).1 h0
    have hz : Q.map u y = 0 := by simpa only [map_zero] using hu
    let S := f.compositionLevelSquare g F G H mF mG mH (leOfHom u)
    have hm := S.cokernelMap_π_mk (hcomp i) (hcomp j) x
    have hclass :
        (cokernel.π (ModuleCat.ofHom
          (f.compositionObstructionMap g (F j) (G j) (H j) (hcomp j)))).hom
          (Submodule.Quotient.mk (S.compositeSquare.preimageMap x)) = 0 := by
      exact hm.symm.trans hz
    exact ⟨j, leOfHom u,
      (f.compositionCokernel_π_mk_eq_zero g (F j) (G j) (H j)
        (hsource j) (hcomp j) (S.compositeSquare.preimageMap x)).1 hclass⟩
  · rintro ⟨j, h, hx⟩
    let S := f.compositionLevelSquare g F G H mF mG mH h
    have hz := (f.compositionCokernel_π_mk_eq_zero g (F j) (G j) (H j)
      (hsource j) (hcomp j) (S.compositeSquare.preimageMap x)).2 hx
    let y : Q.obj i :=
      (cokernel.π (ModuleCat.ofHom
        (f.compositionObstructionMap g (F i) (G i) (H i) (hcomp i)))).hom
        (Submodule.Quotient.mk x)
    have hm : Q.map (homOfLE h) y = 0 :=
      (S.cokernelMap_π_mk (hcomp i) (hcomp j) x).trans hz
    have he := Concrete.colimit_rep_eq_of_exists Q y (0 : Q.obj i)
      ⟨j, homOfLE h, homOfLE h, by simpa only [map_zero] using hm⟩
    simpa only [map_zero] using he

omit [IsFiltered I] in
include hsource in
/-- Any original representative already in its residual denominator gives a zero colimit class. -/
theorem compositionCokernel_colimit_mk_zero_of_mem
    (i : I) (x : (H i).comap (g.comp f))
    (hx : (x : M) ∈ (G i).comap f ⊔ (F i ⊔ (g.comp f).ker)) :
    colimit.ι Q i
      ((cokernel.π (ModuleCat.ofHom
        (f.compositionObstructionMap g (F i) (G i) (H i) (hcomp i)))).hom
        (Submodule.Quotient.mk x)) = 0 := by
  have h := (f.compositionCokernel_π_mk_eq_zero g (F i) (G i) (H i)
    (hsource i) (hcomp i) x).2 hx
  rw [h, map_zero]

end LinearMap

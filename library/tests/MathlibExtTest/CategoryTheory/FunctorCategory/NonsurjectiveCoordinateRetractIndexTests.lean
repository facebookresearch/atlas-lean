/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.FunctorCategory.IndexRetractCoverageComposition
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.InducedCategory
public import Mathlib.LinearAlgebra.Prod

/-!
# A nonsurjective index functor with genuine coordinate-retract coverage

The native category induced on two objects sends false to ℤ and true
to ℤ×ℤ. Its full singleton subindex selects true. Every original index
object is an actual retract of that selected object: false uses coordinate
inclusion/projection, true uses identity. The object function misses false,
so the structural coverage is genuinely weaker than object surjectivity.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory

namespace MathlibExtTest.IndexCoordinateRetractCoverage

/-- **The native two-object module assignment retains distinct original carriers.**
The object false is the integer module, while true is the coordinate
product ℤ×ℤ. Native InducedCategory uses their actual module morphisms.

Source: derived here.
-/
def objects : Bool → ModuleCat.{0} ℤ
  | false => ModuleCat.of ℤ ℤ
  | true => ModuleCat.of ℤ (ℤ × ℤ)

abbrev J := InducedCategory (ModuleCat.{0} ℤ) objects
abbrev K := InducedCategory (ModuleCat.{0} ℤ) (fun _ : Unit => objects true)

/-- **The singleton index selects the actual larger coordinate module.**
The native functor L:K→J sends its only object to true and leaves each
actual endomorphism of ℤ×ℤ unchanged. It has no object-equality or
surjectivity outcome premise.

Source: derived here.
-/
def L : K ⥤ J where
  obj _ := true
  map f := InducedCategory.homMk f.hom

/-- **The original smaller index object is an actual coordinate retract of the selected object.**
The inclusion sends x to (x,0) and the projection reads the first
coordinate. Their native module maps compose to identity on ℤ, giving
false◁true in the native induced index category.

Source: derived here.
-/
def falseRetractTrue : Retract (false : J) (true : J) where
  i := InducedCategory.homMk (ModuleCat.ofHom (LinearMap.inl ℤ ℤ ℤ))
  r := InducedCategory.homMk (ModuleCat.ofHom (LinearMap.fst ℤ ℤ ℤ))
  retract := by
    apply InducedCategory.hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl

/-- **Every original index object is retract-covered by the singleton selection.**
For false use the coordinate retract falseRetractTrue; for true use
native Retract.refl. The original objects remain distinct, with no
substitution of the index map by a surjective one.

Source: derived here.
-/
theorem actual_retract_cover :
    ∀ j : J, ∃ k : K, Nonempty (Retract j (L.obj k)) := by
  intro j
  cases j with
  | false => exact ⟨(), ⟨falseRetractTrue⟩⟩
  | true => exact ⟨(), ⟨Retract.refl _⟩⟩

/-- **The actual singleton index object function is not surjective.**
Its image consists of true, so false has no original preimage. This
contrasts with the genuine structural retract cover proved above.

Source: derived here.
-/
theorem actual_index_not_surjective : ¬ Function.Surjective L.obj := by
  intro h
  obtain ⟨k, hk⟩ := h false
  cases hk

/-- **The nonsurjective index still reflects zero of original coefficient components.**
For any zero-morphism category D, original F,G:J→D and natural map a,
zero at the single selected object true forces a=0. The native coordinate
retract cover supplies the structural reflection theorem.

Source: derived here.
-/
theorem original_coefficient_zero_reflection
    {D : Type*} [Category D] [HasZeroMorphisms D]
    {F G : J ⥤ D} (a : F ⟶ G) :
    a = 0 ↔ ∀ k : K, a.app (L.obj k) = 0 :=
  natTrans_zero_iff_retract_covered_components L actual_retract_cover a

end MathlibExtTest.IndexCoordinateRetractCoverage

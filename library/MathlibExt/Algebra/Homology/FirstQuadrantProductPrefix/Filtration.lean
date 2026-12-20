/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.FirstQuadrantProductPrefix.Successor
public import Mathlib.CategoryTheory.Filtration.Basic

/-!
# The actual kernel filtration of first-quadrant product prefixes

Taking kernels of the original product-prefix projections gives a
monomorphic decreasing filtration of the same total. Every step retains
the original inclusion into the total. Original bicomplex maps act on the
chosen kernels through their actual prefix naturality square.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open CategoryTheory Limits Opposite

universe u v

namespace HomologicalComplex₂.FirstQuadrantProductPrefix

variable {C : Type u} [Category.{v} C] [Abelian C]
  (K : HomologicalComplex₂ Cᵒᵖ (ComplexShape.down ℕ) (ComplexShape.down ℕ))

/-- The actual kernel of a product-prefix projection. -/
abbrev tail (p : ℕ) : CochainComplex C ℕ := kernel (projection K p)

/-- The canonical tail inclusion into the original product total. -/
abbrev tailι (p : ℕ) : tail K p ⟶ (K.total (ComplexShape.down ℕ)).unop :=
  kernel.ι (projection K p)

/-- The actual tail inclusion is killed by its prefix projection. -/
@[reassoc (attr := simp)]
theorem tailι_projection (p : ℕ) : tailι K p ≫ projection K p = 0 :=
  kernel.condition (projection K p)

/-- Enlarging a cut gives the map between the kernels of the actual prefix projections. -/
def tailMap {p q : ℕ} (h : p ≤ q) : tail K q ⟶ tail K p :=
  kernel.map (projection K q) (projection K p) (𝟙 _)
    (transition K h) (by rw [projection_transition, Category.id_comp])

/-- A tail transition retains its actual inclusion into the same product total. -/
@[reassoc (attr := simp)]
theorem tailMap_ι {p q : ℕ} (h : p ≤ q) : tailMap K h ≫ tailι K p = tailι K q := by
  simp only [tailMap, tailι, kernel.map, kernel.lift_ι, Category.comp_id]

/-- Every tail transition is monic because its composite with the tail inclusion is monic. -/
instance tailMap_mono {p q : ℕ} (h : p ≤ q) : Mono (tailMap K h) :=
  mono_of_mono_fac (tailMap_ι K h)

/-- The actual kernel transition at one fixed cut is the identity. -/
@[simp]
theorem tailMap_refl (p : ℕ) : tailMap K (le_refl p) = 𝟙 (tail K p) := by
  apply (cancel_mono (tailι K p)).1
  rw [tailMap_ι, Category.id_comp]

/-- Successive kernel cuts compose to the direct actual cut. -/
@[reassoc (attr := simp)]
theorem tailMap_comp {p q r : ℕ} (h : p ≤ q) (h' : q ≤ r) :
    tailMap K h' ≫ tailMap K h = tailMap K (h.trans h') := by
  apply (cancel_mono (tailι K p)).1
  simp only [Category.assoc, tailMap_ι]

/-- The tails form the decreasing filtration of the original product total. -/
def filtration : Filtration (K.total (ComplexShape.down ℕ)).unop ℕᵒᵖ where
  toMonoOver :=
    { obj p := MonoOver.mk (tailι K p.unop)
      map {p q} f := MonoOver.homMk (tailMap K (leOfHom f.unop))
        (tailMap_ι K (leOfHom f.unop))
      map_id p := Subsingleton.elim _ _
      map_comp f g := Subsingleton.elim _ _ }

/-- The actual filtration object is the kernel of the original prefix projection. -/
@[simp]
theorem filtration_obj (p : ℕ) : (filtration K).obj (op p) = tail K p := rfl

/-- The filtration inclusion is the native kernel inclusion. -/
@[simp]
theorem filtration_ι_app (p : ℕ) : (filtration K).ι.app (op p) = tailι K p := rfl

/-- The filtration transition is the native map between those chosen kernels. -/
@[simp]
theorem filtration_map {p q : ℕ} (h : p ≤ q) :
    (filtration K).diagram.map (homOfLE h).op = tailMap K h := rfl

/-- The adjacent actual step used to form the associated graded object. -/
abbrev tailStep (p : ℕ) : tail K (p + 1) ⟶ tail K p := tailMap K (Nat.le_succ p)

/-- The associated graded object is the categorical cokernel of the actual tail step. -/
abbrev graded (p : ℕ) : CochainComplex C ℕ := cokernel (tailStep K p)

/-- The actual associated-graded projection. -/
abbrev gradedπ (p : ℕ) : tail K p ⟶ graded K p := cokernel.π (tailStep K p)

/-- The adjacent tail step is killed by the actual graded projection. -/
@[reassoc (attr := simp)]
theorem tailStep_gradedπ (p : ℕ) : tailStep K p ≫ gradedπ K p = 0 :=
  cokernel.condition (tailStep K p)

variable {K}
  {L N : HomologicalComplex₂ Cᵒᵖ (ComplexShape.down ℕ) (ComplexShape.down ℕ)}

/-- The original bicomplex map acts on the actual prefix kernels. -/
def tailHom (φ : K ⟶ L) (p : ℕ) : tail L p ⟶ tail K p :=
  kernel.map (projection L p) (projection K p) (totalMap φ) (map φ p)
    (projection_naturality φ p).symm

/-- Tail naturality retains the original total map. -/
@[reassoc (attr := simp)]
theorem tailHom_ι (φ : K ⟶ L) (p : ℕ) :
    tailHom φ p ≫ tailι K p = tailι L p ≫ totalMap φ := by
  simp only [tailHom, tailι, kernel.map, kernel.lift_ι]

/-- Original bicomplex maps commute with the actual tail cuts. -/
@[reassoc]
theorem tailMap_naturality (φ : K ⟶ L) {p q : ℕ} (h : p ≤ q) :
    tailHom φ q ≫ tailMap K h = tailMap L h ≫ tailHom φ p := by
  apply (cancel_mono (tailι K p)).1
  simp only [Category.assoc, tailMap_ι, tailHom_ι]
  rw [← Category.assoc, tailMap_ι]

/-- The original map acts on the actual categorical associated graded object. -/
def gradedHom (φ : K ⟶ L) (p : ℕ) : graded L p ⟶ graded K p :=
  cokernel.map (tailStep L p) (tailStep K p) (tailHom φ (p + 1)) (tailHom φ p)
    (tailMap_naturality φ (Nat.le_succ p)).symm

/-- The associated-graded map retains the actual native cokernel projection. -/
@[reassoc (attr := simp)]
theorem gradedπ_gradedHom (φ : K ⟶ L) (p : ℕ) :
    gradedπ L p ≫ gradedHom φ p = tailHom φ p ≫ gradedπ K p := by
  simp only [gradedHom, gradedπ, cokernel.map, cokernel.π_desc]

/-- Identity maps act identically on the native prefix kernels. -/
@[simp]
theorem tailHom_id (p : ℕ) : tailHom (𝟙 K) p = 𝟙 (tail K p) := by
  apply (cancel_mono (tailι K p)).1
  simp [tailHom_ι, totalMap]

/-- The native total functor reverses composition before taking its kernel maps. -/
@[simp]
theorem totalMap_comp (φ : K ⟶ L) (ψ : L ⟶ N) :
    totalMap (φ ≫ ψ) = totalMap ψ ≫ totalMap φ := by
  simp only [totalMap, HomologicalComplex₂.total.map_comp, op_comp, Functor.map_comp]

/-- Composition of original bicomplex maps reverses the order of native tail maps. -/
@[simp]
theorem tailHom_comp (φ : K ⟶ L) (ψ : L ⟶ N) (p : ℕ) :
    tailHom (φ ≫ ψ) p = tailHom ψ p ≫ tailHom φ p := by
  apply (cancel_mono (tailι K p)).1
  simp only [Category.assoc, tailHom_ι, totalMap_comp]
  rw [← Category.assoc, tailHom_ι, Category.assoc]

end HomologicalComplex₂.FirstQuadrantProductPrefix

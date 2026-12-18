/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Homology.DoubleOriginalArrowMap
public import Mathlib.Algebra.Homology.QuasiIso

/-!
# Actual native integer-double Iso of an original arrow Iso

An original commuting square of actual object Isos yields a native
cochain Iso between the original integer doubles. The inverse square
is derived from the actual original Iso identities, and both returns
follow from native arrow-map composition and identity. This assumes
original object Isos, not a desired cochain-model comparison Iso.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasZeroObject C]
  {X₀ X₁ Y₀ Y₁ : C} {f : X₀ ⟶ X₁} {g : Y₀ ⟶ Y₁}

/-- **The actual original arrow Iso earns its inverse square.**
Local data: $C$ is a category with zero morphisms and a zero object, in independent universes.
The named original arrows are $f:X_0\to X_1$, $g:Y_0\to Y_1$ (and $h:Z_0\to Z_1$ if used).
Their actual native integer doubles have the named original objects in degrees $0,1$.
An input square consists of the named $p,q$ with $f;q=p;g$; all displayed maps are original maps.

Fix $C$ with zero morphisms and a zero object, original $f:X_0\to X_1$, $g:Y_0\to Y_1$,
actual object Isos $p:X_0\cong Y_0$, $q:X_1\cong Y_1$, and $f;q.hom=p.hom;g$.
Then $g;q.inv=p.inv;f$ follows from the original Iso identities.

Source: derived here.
-/
theorem originalArrowIso_inverse_square (p : X₀ ≅ Y₀) (q : X₁ ≅ Y₁)
    (w : f ≫ q.hom = p.hom ≫ g) : g ≫ q.inv = p.inv ≫ f := by
  apply (cancel_mono q.hom).1
  calc
    _ = g := by simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    _ = p.inv ≫ (p.hom ≫ g) := by simp only [Iso.inv_hom_id_assoc]
    _ = p.inv ≫ (f ≫ q.hom) := by rw [← w]
    _ = _ := (Category.assoc _ _ _).symm

/-- **Actual native integer-double Iso from the original arrow Isos.**
Local data: $C$ is a category with zero morphisms and a zero object, in independent universes.
The named original arrows are $f:X_0\to X_1$, $g:Y_0\to Y_1$ (and $h:Z_0\to Z_1$ if used).
Their actual native integer doubles have the named original objects in degrees $0,1$.
An input square consists of the named $p,q$ with $f;q=p;g$; all displayed maps are original maps.

Fix $C,f,g,p,q,w$ as above. The native cochain Iso
$\operatorname{double}(f)\cong\operatorname{double}(g)$ has forward original
components $(p.hom,q.hom)$ and inverse components $(p.inv,q.inv)$.
The original square, not an expected cochain Iso, is the input.

Source: derived here.
-/
def doubleOriginalArrowIso (p : X₀ ≅ Y₀) (q : X₁ ≅ Y₁)
    (w : f ≫ q.hom = p.hom ≫ g) :
    double f (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl) ≅
      double g (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl) where
  hom := doubleOriginalArrowMap p.hom q.hom w
  inv := doubleOriginalArrowMap p.inv q.inv (originalArrowIso_inverse_square p q w)
  hom_inv_id := by
    rw [doubleOriginalArrowMap_comp]
    simp only [Iso.hom_inv_id]
    exact doubleOriginalArrowMap_id
  inv_hom_id := by
    rw [doubleOriginalArrowMap_comp]
    simp only [Iso.inv_hom_id]
    exact doubleOriginalArrowMap_id

/-- **The actual original arrow Iso has its native source-object component.**
Local data: $C$ is a category with zero morphisms and a zero object, in independent universes.
The named original arrows are $f:X_0\to X_1$, $g:Y_0\to Y_1$ (and $h:Z_0\to Z_1$ if used).
Their actual native integer doubles have the named original objects in degrees $0,1$.
An input square consists of the named $p,q$ with $f;q=p;g$; all displayed maps are original maps.

Fix $C,f,g,p,q,w$ as above. The actual degree-zero component is
$e_0^f;p.hom;(e_0^g)^{-1}$, retaining the original object Isos.

Source: derived here.
-/
theorem doubleOriginalArrowIso_hom_zero (p : X₀ ≅ Y₀) (q : X₁ ≅ Y₁)
    (w : f ≫ q.hom = p.hom ≫ g) :
    (doubleOriginalArrowIso p q w).hom.f 0 =
      (doubleXIso₀ f (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl)).hom ≫ p.hom ≫
        (doubleXIso₀ g (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl)).inv :=
  doubleOriginalArrowMap_zero p.hom q.hom w

/-- **The actual original arrow Iso has its native target-object component.**
Local data: $C$ is a category with zero morphisms and a zero object, in independent universes.
The named original arrows are $f:X_0\to X_1$, $g:Y_0\to Y_1$ (and $h:Z_0\to Z_1$ if used).
Their actual native integer doubles have the named original objects in degrees $0,1$.
An input square consists of the named $p,q$ with $f;q=p;g$; all displayed maps are original maps.

Fix $C,f,g,p,q,w$ as above. The actual degree-one component is
$e_1^f;q.hom;(e_1^g)^{-1}$, retaining the original object Isos.

Source: derived here.
-/
theorem doubleOriginalArrowIso_hom_one (p : X₀ ≅ Y₀) (q : X₁ ≅ Y₁)
    (w : f ≫ q.hom = p.hom ≫ g) :
    (doubleOriginalArrowIso p q w).hom.f 1 =
      (doubleXIso₁ f (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl) (by decide)).hom ≫ q.hom ≫
        (doubleXIso₁ g (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl) (by decide)).inv :=
  doubleOriginalArrowMap_one p.hom q.hom w

/-- **Actual original-arrow Iso maps are native quasi-isomorphisms.**
Local data: $C$ is a category with zero morphisms and a zero object, in independent universes.
The named original arrows are $f:X_0\to X_1$, $g:Y_0\to Y_1$ (and $h:Z_0\to Z_1$ if used).
Their actual native integer doubles have the named original objects in degrees $0,1$.
An input square consists of the named $p,q$ with $f;q=p;g$; all displayed maps are original maps.

Fix $C,f,g,p,q,w$ as above and assume $C$ has native homology.
The actual native cochain map of the original object Isos is a quasi-isomorphism,
because the full cochain Iso has been constructed from those original data.

Source: derived here.
-/
theorem doubleOriginalArrowIso_quasiIso [CategoryWithHomology C]
    (p : X₀ ≅ Y₀) (q : X₁ ≅ Y₁) (w : f ≫ q.hom = p.hom ≫ g) :
    QuasiIso (doubleOriginalArrowMap p.hom q.hom w) := by
  let e := doubleOriginalArrowIso p q w
  change QuasiIso e.hom
  infer_instance

end HomologicalComplex

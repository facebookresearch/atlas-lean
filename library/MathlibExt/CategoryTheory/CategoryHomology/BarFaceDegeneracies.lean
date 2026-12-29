/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua

module

public import MathlibExt.CategoryTheory.CategoryHomology.BarDegeneracies

/-!
# Face-degeneracy identities for coefficient bars

Deleting and repeating vertices in a composable-arrow chain satisfy the two
ordered commutation identities and the two cancellation identities. Applying
the coefficient functor and the coproduct injections gives the corresponding
mixed simplicial identities of coefficient bar maps.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits CategoryTheory.nerve

universe w v₁ v₂ u₁ u₂

namespace CategoryTheory.CategoryHomology

variable {C : Type u₁} [Category.{v₁} C]
  {A : Type u₂} [Category.{v₂} A]
  [HasCoproducts.{max u₁ v₁} A]
  (M : CategoryTheory.Functor C A)

omit [HasCoproducts.{max u₁ v₁} A] in
private lemma mapLeftHom_comp_eq {Δ₁ Δ₂ Δ₃ : SimplexCategoryᵒᵖ}
    (f : Δ₁ ⟶ Δ₂) (g : Δ₂ ⟶ Δ₃) {k : Δ₁ ⟶ Δ₃} (h : f ≫ g = k)
    (F : (nerve C).obj Δ₁) :
    (mapLeftHom f F ≫ mapLeftHom g ((nerve C).map f F)) ≫
      eqToHom (X := ((nerve C).map (f ≫ g) F).left)
        (congrArg (fun a : Δ₁ ⟶ Δ₃ ↦ ((nerve C).map a F).left) h) =
    mapLeftHom k F := by
  subst k
  exact (Category.comp_id _).trans (mapLeftHom_comp (C := C) f g F)

omit [HasCoproducts.{max u₁ v₁} A] in
/-- For `i : Fin (n + 2)`, `j : Fin (n + 1)`, `i ≤ j.castSucc` and an
`(n + 1)`-chain `F`, duplicating `j.succ` then deleting `i.castSucc`, followed by
left-object transport along `SSet.δ_comp_σ_of_le_apply hij F`, equals deleting `i` then
 duplicating `j`:
`(degeneracyLeftHom j.succ F ≫ faceLeftHom i.castSucc ((nerve C).σ j.succ F)) ≫ eqToHom _ =
faceLeftHom i F ≫ degeneracyLeftHom j ((nerve C).δ i F)`. -/
theorem leftHom_face_degeneracy_of_le {n : ℕ}
    (i : Fin (n + 2)) (j : Fin (n + 1)) (hij : i ≤ j.castSucc)
    (F : ComposableArrows C (n + 1)) :
    (degeneracyLeftHom j.succ F ≫
        faceLeftHom i.castSucc ((nerve C).σ j.succ F)) ≫
      eqToHom (congrArg (fun K : ComposableArrows C (n + 1) ↦ K.left)
        (SSet.δ_comp_σ_of_le_apply (S := nerve C) hij F)) =
    faceLeftHom i F ≫ degeneracyLeftHom j ((nerve C).δ i F) := by
  exact (mapLeftHom_comp_eq (C := C)
    (SimplexCategory.σ j.succ).op (SimplexCategory.δ i.castSucc).op
    (congrArg Quiver.Hom.op (SimplexCategory.δ_comp_σ_of_le hij)) F).trans
    (mapLeftHom_comp (C := C) (SimplexCategory.δ i).op (SimplexCategory.σ j).op F).symm

omit [HasCoproducts.{max u₁ v₁} A] in
/-- For `i : Fin (n + 1)` and an `n`-chain `F`, duplicating `i` and then
 deleting `i.castSucc` gives the identity on `F.left` after left-object transport along
`SSet.δ_comp_σ_self_apply i F`:
`(degeneracyLeftHom i F ≫ faceLeftHom i.castSucc ((nerve C).σ i F)) ≫ eqToHom _ = 𝟙 F.left`. -/
theorem leftHom_face_degeneracy_self {n : ℕ} (i : Fin (n + 1))
    (F : ComposableArrows C n) :
    (degeneracyLeftHom i F ≫
        faceLeftHom i.castSucc ((nerve C).σ i F)) ≫
      eqToHom (congrArg (fun K : ComposableArrows C n ↦ K.left)
        (SSet.δ_comp_σ_self_apply (S := nerve C) i F)) =
    𝟙 F.left := by
  exact (mapLeftHom_comp_eq (C := C)
    (SimplexCategory.σ i).op (SimplexCategory.δ i.castSucc).op
    (congrArg Quiver.Hom.op (SimplexCategory.δ_comp_σ_self (i := i))) F).trans
    (mapLeftHom_id (C := C) (Opposite.op (SimplexCategory.mk n)) F)

omit [HasCoproducts.{max u₁ v₁} A] in
/-- For `i : Fin (n + 1)` and an `n`-chain `F`, duplicating `i` and then
 deleting `i.succ` gives the identity on `F.left` after left-object transport along
`SSet.δ_comp_σ_succ_apply i F`:
`(degeneracyLeftHom i F ≫ faceLeftHom i.succ ((nerve C).σ i F)) ≫ eqToHom _ = 𝟙 F.left`. -/
theorem leftHom_face_degeneracy_succ {n : ℕ} (i : Fin (n + 1))
    (F : ComposableArrows C n) :
    (degeneracyLeftHom i F ≫
        faceLeftHom i.succ ((nerve C).σ i F)) ≫
      eqToHom (congrArg (fun K : ComposableArrows C n ↦ K.left)
        (SSet.δ_comp_σ_succ_apply (S := nerve C) i F)) =
    𝟙 F.left := by
  exact (mapLeftHom_comp_eq (C := C)
    (SimplexCategory.σ i).op (SimplexCategory.δ i.succ).op
    (congrArg Quiver.Hom.op (SimplexCategory.δ_comp_σ_succ (i := i))) F).trans
    (mapLeftHom_id (C := C) (Opposite.op (SimplexCategory.mk n)) F)

omit [HasCoproducts.{max u₁ v₁} A] in
/-- For `i : Fin (n + 2)`, `j : Fin (n + 1)`, `j.castSucc < i` and an
`(n + 1)`-chain `F`, duplicating `j.castSucc` then deleting `i.succ`, followed by
left-object transport along `SSet.δ_comp_σ_of_gt_apply hji F`, equals deleting `i` then
 duplicating `j`:
`(degeneracyLeftHom j.castSucc F ≫ faceLeftHom i.succ ((nerve C).σ j.castSucc F)) ≫ eqToHom _ =
faceLeftHom i F ≫ degeneracyLeftHom j ((nerve C).δ i F)`. -/
theorem leftHom_face_degeneracy_of_gt {n : ℕ}
    (i : Fin (n + 2)) (j : Fin (n + 1)) (hji : j.castSucc < i)
    (F : ComposableArrows C (n + 1)) :
    (degeneracyLeftHom j.castSucc F ≫
        faceLeftHom i.succ ((nerve C).σ j.castSucc F)) ≫
      eqToHom (congrArg (fun K : ComposableArrows C (n + 1) ↦ K.left)
        (SSet.δ_comp_σ_of_gt_apply (S := nerve C) hji F)) =
    faceLeftHom i F ≫ degeneracyLeftHom j ((nerve C).δ i F) := by
  exact (mapLeftHom_comp_eq (C := C)
    (SimplexCategory.σ j.castSucc).op (SimplexCategory.δ i.succ).op
    (congrArg Quiver.Hom.op (SimplexCategory.δ_comp_σ_of_gt hji)) F).trans
    (mapLeftHom_comp (C := C) (SimplexCategory.δ i).op (SimplexCategory.σ j).op F).symm

omit [HasCoproducts.{max u₁ v₁} A] in
/-- For `i : Fin (n + 2)`, `j : Fin (n + 1)`, `i ≤ j.castSucc` and an
`(n + 1)`-chain `F`, the coefficient paths for duplicating `j.succ` then deleting
`i.castSucc`, transported along `SSet.δ_comp_σ_of_le_apply hij F` on `K ↦ M.obj K.left`,
equal the paths for deleting `i` then duplicating `j`:
`(coefficientDegeneracyHom M j.succ F ≫ coefficientFaceHom M i.castSucc ((nerve C).σ j.succ F)) ≫
eqToHom _ = coefficientFaceHom M i F ≫ coefficientDegeneracyHom M j ((nerve C).δ i F)`. -/
theorem coefficientHom_face_degeneracy_of_le {n : ℕ}
    (i : Fin (n + 2)) (j : Fin (n + 1)) (hij : i ≤ j.castSucc)
    (F : ComposableArrows C (n + 1)) :
    (coefficientDegeneracyHom M j.succ F ≫
        coefficientFaceHom M i.castSucc ((nerve C).σ j.succ F)) ≫
      eqToHom (congrArg (fun K : ComposableArrows C (n + 1) ↦ M.obj K.left)
        (SSet.δ_comp_σ_of_le_apply (S := nerve C) hij F)) =
    coefficientFaceHom M i F ≫
      coefficientDegeneracyHom M j ((nerve C).δ i F) := by
  have h := congrArg M.map (leftHom_face_degeneracy_of_le i j hij F)
  simpa only [coefficientDegeneracyHom, coefficientFaceHom,
    Functor.map_comp, eqToHom_map, Category.assoc] using h

omit [HasCoproducts.{max u₁ v₁} A] in
/-- For `i : Fin (n + 1)` and an `n`-chain `F`, the coefficient paths for
 duplicating `i` and deleting `i.castSucc`, followed by the coefficient transport induced
by `SSet.δ_comp_σ_self_apply i F`, give the identity:
`(coefficientDegeneracyHom M i F ≫ coefficientFaceHom M i.castSucc ((nerve C).σ i F)) ≫
eqToHom _ = 𝟙 (M.obj F.left)`. -/
theorem coefficientHom_face_degeneracy_self {n : ℕ} (i : Fin (n + 1))
    (F : ComposableArrows C n) :
    (coefficientDegeneracyHom M i F ≫
        coefficientFaceHom M i.castSucc ((nerve C).σ i F)) ≫
      eqToHom (congrArg (fun K : ComposableArrows C n ↦ M.obj K.left)
        (SSet.δ_comp_σ_self_apply (S := nerve C) i F)) =
    𝟙 (M.obj F.left) := by
  have h := congrArg M.map (leftHom_face_degeneracy_self i F)
  simpa only [coefficientDegeneracyHom, coefficientFaceHom,
    Functor.map_comp, eqToHom_map, Category.assoc, Functor.map_id] using h

omit [HasCoproducts.{max u₁ v₁} A] in
/-- For `i : Fin (n + 1)` and an `n`-chain `F`, the coefficient paths for
 duplicating `i` and deleting `i.succ`, followed by the coefficient transport induced
by `SSet.δ_comp_σ_succ_apply i F`, give the identity:
`(coefficientDegeneracyHom M i F ≫ coefficientFaceHom M i.succ ((nerve C).σ i F)) ≫
eqToHom _ = 𝟙 (M.obj F.left)`. -/
theorem coefficientHom_face_degeneracy_succ {n : ℕ} (i : Fin (n + 1))
    (F : ComposableArrows C n) :
    (coefficientDegeneracyHom M i F ≫
        coefficientFaceHom M i.succ ((nerve C).σ i F)) ≫
      eqToHom (congrArg (fun K : ComposableArrows C n ↦ M.obj K.left)
        (SSet.δ_comp_σ_succ_apply (S := nerve C) i F)) =
    𝟙 (M.obj F.left) := by
  have h := congrArg M.map (leftHom_face_degeneracy_succ i F)
  simpa only [coefficientDegeneracyHom, coefficientFaceHom,
    Functor.map_comp, eqToHom_map, Category.assoc, Functor.map_id] using h

omit [HasCoproducts.{max u₁ v₁} A] in
/-- For `i : Fin (n + 2)`, `j : Fin (n + 1)`, `j.castSucc < i` and an
`(n + 1)`-chain `F`, the coefficient paths for duplicating `j.castSucc` then deleting
`i.succ`, transported along `SSet.δ_comp_σ_of_gt_apply hji F` on `K ↦ M.obj K.left`,
equal those for deleting `i` then duplicating `j`:
`(coefficientDegeneracyHom M j.castSucc F ≫ coefficientFaceHom M i.succ ((nerve C).σ j.castSucc F)) ≫
eqToHom _ = coefficientFaceHom M i F ≫ coefficientDegeneracyHom M j ((nerve C).δ i F)`. -/
theorem coefficientHom_face_degeneracy_of_gt {n : ℕ}
    (i : Fin (n + 2)) (j : Fin (n + 1)) (hji : j.castSucc < i)
    (F : ComposableArrows C (n + 1)) :
    (coefficientDegeneracyHom M j.castSucc F ≫
        coefficientFaceHom M i.succ ((nerve C).σ j.castSucc F)) ≫
      eqToHom (congrArg (fun K : ComposableArrows C (n + 1) ↦ M.obj K.left)
        (SSet.δ_comp_σ_of_gt_apply (S := nerve C) hji F)) =
    coefficientFaceHom M i F ≫
      coefficientDegeneracyHom M j ((nerve C).δ i F) := by
  have h := congrArg M.map (leftHom_face_degeneracy_of_gt i j hji F)
  simpa only [coefficientDegeneracyHom, coefficientFaceHom,
    Functor.map_comp, eqToHom_map, Category.assoc] using h

/-- For `i : Fin (n + 2)`, `j : Fin (n + 1)` with `i ≤ j.castSucc`,
duplicating `j.succ` then deleting `i.castSucc` equals deleting `i` then duplicating `j`:
`coefficientBarDegeneracy M j.succ ≫ coefficientBarFace M i.castSucc =
coefficientBarFace M i ≫ coefficientBarDegeneracy M j`. -/
theorem coefficientBar_face_degeneracy_of_le {n : ℕ}
    (i : Fin (n + 2)) (j : Fin (n + 1)) (hij : i ≤ j.castSucc) :
    coefficientBarDegeneracy M j.succ ≫ coefficientBarFace M i.castSucc =
      coefficientBarFace M i ≫ coefficientBarDegeneracy M j := by
  simpa only [coefficientBarSimplicial_δ, coefficientBarSimplicial_σ, coefficientBarSimplicial_obj] using
    (coefficientBarSimplicial M).δ_comp_σ_of_le hij

/-- For `i : Fin (n + 2)`, `j : Fin (n + 1)` with `j.castSucc < i`,
duplicating `j.castSucc` then deleting `i.succ` equals deleting `i` then duplicating `j`:
`coefficientBarDegeneracy M j.castSucc ≫ coefficientBarFace M i.succ =
coefficientBarFace M i ≫ coefficientBarDegeneracy M j`. -/
theorem coefficientBar_face_degeneracy_of_gt {n : ℕ}
    (i : Fin (n + 2)) (j : Fin (n + 1)) (hji : j.castSucc < i) :
    coefficientBarDegeneracy M j.castSucc ≫ coefficientBarFace M i.succ =
      coefficientBarFace M i ≫ coefficientBarDegeneracy M j := by
  simpa only [coefficientBarSimplicial_δ, coefficientBarSimplicial_σ, coefficientBarSimplicial_obj] using
    (coefficientBarSimplicial M).δ_comp_σ_of_gt hji

/-- For `i : Fin (n + 1)`, duplicating `i` and then deleting `i.castSucc`
is the identity in degree `n`:
`coefficientBarDegeneracy M i ≫ coefficientBarFace M i.castSucc = 𝟙 _`. -/
theorem coefficientBar_face_degeneracy_self {n : ℕ} (i : Fin (n + 1)) :
    coefficientBarDegeneracy M i ≫ coefficientBarFace M i.castSucc = 𝟙 _ := by
  simpa only [coefficientBarSimplicial_δ, coefficientBarSimplicial_σ, coefficientBarSimplicial_obj] using
    (coefficientBarSimplicial M).δ_comp_σ_self (i := i)

/-- For `i : Fin (n + 1)`, duplicating `i` and then deleting `i.succ`
is the identity in degree `n`:
`coefficientBarDegeneracy M i ≫ coefficientBarFace M i.succ = 𝟙 _`. -/
theorem coefficientBar_face_degeneracy_succ {n : ℕ} (i : Fin (n + 1)) :
    coefficientBarDegeneracy M i ≫ coefficientBarFace M i.succ = 𝟙 _ := by
  simpa only [coefficientBarSimplicial_δ, coefficientBarSimplicial_σ, coefficientBarSimplicial_obj] using
    (coefficientBarSimplicial M).δ_comp_σ_succ (i := i)

end CategoryTheory.CategoryHomology

end

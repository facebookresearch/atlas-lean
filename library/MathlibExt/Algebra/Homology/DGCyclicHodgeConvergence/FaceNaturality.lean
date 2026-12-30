/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence.FaceRelations

/-!
# Coefficient maps and the diagonal

Homogeneous transformations act on the first factor and commute with the horizontal
boundary. For the specified diagonal, transport of the coefficient converts the
faces to the native cyclic bar faces.
-/

@[expose] public noncomputable section

namespace MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence

open _root_.CategoryTheory MonoidalCategory HomologicalComplex CochainComplex.HomComplex
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGBarDiagonalModels
open MathlibExt.CategoryTheory.DGAlgebraCategoryModels
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.Algebra.Homology.DGCyclicBarModels
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false

universe u

variable {k : Type u} [CommRing k] (A : DGAlgebra k)

open Opposite

variable {V W : Coeff A} {p q n m i j t : ℤ} (η : DGHom k t V W)

/-- The cochain of a homogeneous transformation at the coefficient object. -/
abbrev component : Cochain (coeffValue A V) (coeffValue A W) t :=
  DGFunctor.dgApp k t (op (op (point A), point A)) η

private lemma component_act (e : DGHom k p (op (point A), point A) (op (point A), point A))
    (z : (coeffValue A V).X n) (h : n + p = i) (d : i + t = m) (s : n + t = j) :
    ((component A η).v i m d).hom (act (point A) V e z h) =
      (t * p).negOnePow • act (point A) W e (((component A η).v n j s).hom z) (by omega) := by
  have w := DGFunctor.dgComp_dgMap_dgApp k η (X := op (op (point A), point A))
    (Y := op (op (point A), point A)) e rfl (add_comm _ _)
  rw [dgComp_linearHomComplex, dgComp_linearHomComplex] at w
  have w' := congrArg ((p * t).negOnePow⁻¹ • ·) w
  simp only [inv_smul_smul] at w'
  have v := Cochain.congr_v w' n m (by omega)
  rw [Cochain.units_smul_v, Cochain.comp_v _ _ rfl n i m h d,
    Cochain.comp_v _ _ (add_comm _ _) n j m s (by omega)] at v
  simp only [act_eval, cochainEval_apply]
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom v) z

private lemma component_right (z : (coeffValue A V).X n) (a : A.X.X p)
    (h : n + p = i) (d : i + t = m) (s : n + t = j) :
    ((component A η).v i m d).hom (rightAct (point A) V z a h) =
      rightAct (point A) W (((component A η).v n j s).hom z) a (by omega) := by
  rw [rightAct, rightAct, map_zsmul_unit, component_act A η _ z h d s, smul_smul,
    ← Int.negOnePow_add, ← add_mul, s]

private lemma component_left (a : A.X.X p) (z : (coeffValue A V).X n)
    (h : p + n = i) (d : i + t = m) (s : n + t = j) :
    ((component A η).v i m d).hom (leftAct (point A) V a z h) =
      (t * p).negOnePow • leftAct (point A) W a (((component A η).v n j s).hom z) (by omega) :=
  component_act A η _ z ((add_comm _ _).trans h) d s

/-- Apply a homogeneous coefficient transformation with the word unchanged. -/
abbrev applyCoeff (l : ℕ) : Cochain (block A V l) (block A W l) t :=
  first (tensorPower A.X l) (component A η)

private lemma natural_initial (l : ℕ) (h : n + t = m) :
    (initial A V l).f n ≫ (applyCoeff A η l).v n m h =
      (applyCoeff A η (l + 1)).v n m h ≫ (initial A W l).f m := by
  refine tensor_ext fun p q e z w ↦ ?_
  induction w using tensor_induction (K := A.X) (L := tensorPower A.X l) with
  | add _ _ hx hy => rw [tensor_add, map_add, map_add, hx, hy]
  | pure i j d a y =>
    simp only [applyCoeff, ModuleCat.hom_comp, LinearMap.comp_apply]
    rw [first_apply _ _ _ rfl]
    erw [initial_apply A V l rfl d e z a y, initial_apply A W l rfl d _ _ a y]
    rw [first_apply _ _ _ (by omega : p + i + t = p + t + i),
      component_right A η _ _ _ _ (rfl : p + t = _)]

private lemma natural_terminal (l : ℕ) (h : n + t = m) :
    (terminalFace A V l).f n ≫ (applyCoeff A η l).v n m h =
      (applyCoeff A η (l + 1)).v n m h ≫ (terminalFace A W l).f m := by
  refine tensor_ext fun p q e z w ↦ ?_
  induction w using snoc_induction A l with
  | add _ _ hx hy => rw [tensor_add, map_add, map_add, hx, hy]
  | pure i j d y a =>
    simp only [applyCoeff, ModuleCat.hom_comp, LinearMap.comp_apply]
    rw [first_apply _ _ _ rfl, terminal_apply A V l rfl, terminal_apply A W l rfl,
      map_zsmul_unit, first_apply _ _ _ (add_assoc j p t), component_left A η a z _ _ rfl,
      tensor_sign, smul_smul, ← Int.negOnePow_add, ← add_mul, add_right_comm p i t]

/-- Every face intertwines homogeneous transformations at the coefficient. -/
lemma natural_face (l : ℕ) (u : Fin (l + 2)) (h : n + t = m) :
    (face A V l u).f n ≫ (applyCoeff A η l).v n m h =
      (applyCoeff A η (l + 1)).v n m h ≫ (face A W l u).f m := by
  induction u using Fin.lastCases with
  | last => rw [face_last, face_last, natural_terminal]
  | cast u =>
    rw [face_castSucc, face_castSucc]
    induction u using Fin.cases with
    | zero => rw [straight_zero, straight_zero, natural_initial]
    | succ v =>
      cases l with
      | zero => exact Fin.elim0 v
      | succ l =>
        rw [straight_succ, straight_succ]
        refine tensor_ext fun p q e z w ↦ ?_
        simp only [applyCoeff, ModuleCat.hom_comp, LinearMap.comp_apply]
        rw [first_apply _ _ _ rfl, tensor_map, tensor_map, first_apply _ _ _ rfl]
        rfl

/-- Evaluation in a cochain degree distributes over a finite sum by
`Functor.map_sum` for the additive evaluation functor. -/
lemma sum_f {X Y : Cochains k} {I : Type} [Fintype I] (f : I → (X ⟶ Y)) (n : ℤ) :
    (∑ i, f i).f n = ∑ i, (f i).f n :=
  (HomologicalComplex.eval (ModuleCat k) (.up ℤ) n).map_sum f _

open Preadditive

/-- Homogeneous transformations commute with the alternating horizontal boundary. -/
lemma natural_boundary (l : ℕ) (h : n + t = m) :
    (boundary A V l).f n ≫ (applyCoeff A η l).v n m h =
      (applyCoeff A η (l + 1)).v n m h ≫ (boundary A W l).f m := by
  simp only [boundary, sum_f, zsmul_f_apply, sum_comp, comp_sum,
    zsmul_comp, comp_zsmul, natural_face]

variable (D : EnvelopingModuleModel (diagonal (algebraCategory A)))

/-- Transport the diagonal coefficient in a word of length `l`. -/
def diagonalBlock (l : ℕ) : block A D.module l ≅ tensorPower A.X (l + 1) :=
  (diagonalIso (point A) D : coeffValue A D.module ≅ A.X) ⊗ᵢ Iso.refl (tensorPower A.X l)

private lemma diagonal_apply (l : ℕ) (e : p + q = n) (z : (coeffValue A D.module).X p)
    (w : (tensorPower A.X l).X q) :
    ((diagonalBlock A D l).hom.f n).hom (tensorElement (coeffValue A D.module) _ e z w) =
      tensorElement A.X (tensorPower A.X l) e (((diagonalIso (point A) D).hom.f p).hom z) w :=
  tensor_map (diagonalIso (point A) D).hom (𝟙 (tensorPower A.X l)) e z w

private lemma diagonal_initial (l : ℕ) :
    initial A D.module l ≫ (diagonalBlock A D l).hom =
      (diagonalBlock A D (l + 1)).hom ≫ internalFace A l 0 := by
  refine HomologicalComplex.Hom.ext (funext fun n ↦ ?_)
  refine tensor_ext fun p q e z w ↦ ?_
  induction w using tensor_induction (K := A.X) (L := tensorPower A.X l) with
  | add _ _ hx hy => rw [tensor_add, map_add, map_add, hx, hy]
  | pure i j d a y =>
    simp only [comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
    rw [diagonal_apply]
    erw [initial_apply A D.module l rfl d e z a y, head_apply A l rfl d e _ a y]
    rw [diagonal_apply, diagonal_right_mul]

private lemma diagonal_terminal_aux (l : ℕ)
    (R : tensorPower A.X (l + 2) ⟶ tensorPower A.X (l + 2))
    (hr : ∀ {i j n : ℤ} (e : i + j = n) (x : (tensorPower A.X (l + 1)).X i) (y : A.X.X j),
      (R.f n).hom (snoc A.X (l + 1) e x y) =
        (i * j).negOnePow • tensorElement A.X (tensorPower A.X (l + 1))
          (by omega : j + i = n) y x) :
    terminalFace A D.module l ≫ (diagonalBlock A D l).hom =
      (diagonalBlock A D (l + 1)).hom ≫
        R ≫ internalFace A l 0 := by
  refine HomologicalComplex.Hom.ext (funext fun n ↦ ?_)
  refine tensor_ext fun p q e z w ↦ ?_
  induction w using snoc_induction A l with
  | add _ _ hx hy => rw [tensor_add, map_add, map_add, hx, hy]
  | pure i j d y a =>
    simp only [comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
    rw [terminal_apply A D.module l rfl, map_zsmul_unit, diagonal_apply, diagonal_left_mul,
      diagonal_apply, ← snoc_cons A.X l rfl (by omega : p + i + j = n) d, hr,
      map_zsmul_unit]
    erw [head_apply A l rfl rfl _ a _ y]

private lemma diagonal_terminal (l : ℕ) :
    terminalFace A D.module l ≫ (diagonalBlock A D l).hom =
      (diagonalBlock A D (l + 1)).hom ≫
        (cyclicRotation A.X (l + 1)).hom ≫ internalFace A l 0 :=
  diagonal_terminal_aux A D l _ (fun e x y ↦ rotate_snoc A.X (l + 1) e x y)

private lemma diagonal_internal (l : ℕ) (u : Fin (l + 1)) :
    (𝟙 (coeffValue A D.module) ⊗ₘ internalFace A l u) ≫ (diagonalBlock A D (l + 1)).hom =
      (diagonalBlock A D (l + 2)).hom ≫ internalFace A (l + 1) u.succ := by
  have h : internalFace A (l + 1) u.succ = 𝟙 A.X ⊗ₘ internalFace A l u := by
    simp only [internalFace, Fin.cases_succ]
  rw [h]
  let f : coeffValue A D.module ⟶ A.X := (diagonalIso (point A) D).hom
  change (_ ⊗ₘ _) ≫ (f ⊗ₘ 𝟙 (tensorPower A.X (l + 1))) =
    (f ⊗ₘ 𝟙 (tensorPower A.X (l + 2))) ≫ (_ ⊗ₘ _)
  rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id,
    Category.id_comp, Category.comp_id]

/-- The transported faces on the specified diagonal are the cyclic bar faces. -/
lemma diagonal_face (l : ℕ) (u : Fin (l + 2)) :
    face A D.module l u ≫ (diagonalBlock A D l).hom =
      (diagonalBlock A D (l + 1)).hom ≫ barFace A l u := by
  induction u using Fin.lastCases with
  | last => rw [face_last, barFace, Fin.lastCases_last, diagonal_terminal]
  | cast v =>
    rw [face_castSucc, barFace, Fin.lastCases_castSucc]
    induction v using Fin.cases with
    | zero => rw [straight_zero, diagonal_initial]
    | succ u =>
      cases l with
      | zero => exact Fin.elim0 u
      | succ l => rw [straight_succ, diagonal_internal]

/-- Transport to the algebra converts the horizontal boundary for the specified
diagonal to the alternating sum of the prescribed cyclic bar faces. -/
lemma diagonal_boundary (l : ℕ) :
    boundary A D.module l ≫ (diagonalBlock A D l).hom =
      (diagonalBlock A D (l + 1)).hom ≫
        ∑ i : Fin (l + 2), (-1 : ℤ) ^ i.val • barFace A l i := by
  simp only [boundary, sum_comp, comp_sum, zsmul_comp, comp_zsmul, diagonal_face]

end MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence

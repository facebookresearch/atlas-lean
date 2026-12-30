/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.SchubertDiagonalFamilies
public import MathlibExt.AlgebraicGeometry.LineBundleTaskContracts
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Homogeneous weight lines with actual adapted-frame transitions

An adapted frame is an actual invertible matrix sending the standard
coordinate flag to the given native flag. A weight line is an actual
invertible module sheaf, with its trivializing section in every adapted
frame. Sections pull back by the native module pullback, and change of an
upper triangular frame acts by the literal inverse weight character. These
conditions determine the line globally; unrelated fibrewise isomorphisms
would not suffice.

Convention: positive fundamental weight gives the dual determinant of the
tautological subspace, hence the Plücker O(1). This is the normalization of
Brion, math/0410240v1, Proposition 1.4.3 and the Plücker discussion after
Definition 1.4.4. The preceding displayed associated-quotient action in v1
uses the opposite character sign; the inverse character here records the
adaptation needed for its positive Chevalley coefficients.

Native matrix, pullback and tilde definitions are Mathlib
56a005855ea17e0b0958f73ec801ae140b0a1679 (Apache 2.0); imported ordinary
tensor/pullback support retains its Stacks/Mathlib credits.
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.FlagWeightLineBundles

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
open GeneralFlagSchemes SchubertDiagonalFamilies LineBundleTaskContracts
open CoherentCurveLinearSeries
open scoped TensorProduct

def matrixLinear (A : CommAlgCat.{0} ℂ) {n : ℕ} (g : Matrix.GeneralLinearGroup (Fin n) A) :
    ExtendedSpace A n →ₗ[A] ExtendedSpace A n :=
  let e := TensorProduct.piScalarRight ℂ A A (Fin n)
  e.symm.toLinearMap ∘ₗ Matrix.toLin' (g : Matrix (Fin n) (Fin n) A) ∘ₗ e.toLinearMap

def IsAdaptedFrame (A : CommAlgCat.{0} ℂ) {n : ℕ}
    (F : AffineFlag A n (fullShape n)) (g : Matrix.GeneralLinearGroup (Fin n) A) : Prop :=
  ∀ d : Step (fullShape n), (F.term d).toSubmodule =
    (coordinateSubmodule A n 1 d.val).map (matrixLinear A g)

structure BorelMatrix (A : CommAlgCat.{0} ℂ) (n : ℕ) where
  matrix : Matrix.GeneralLinearGroup (Fin n) A
  upper : ∀ i j : Fin n, j < i → matrix i j = 0
  diagonal : Fin n → Aˣ
  diagonal_value : ∀ i, (diagonal i : A) = matrix i i

def weightCharacter {A : CommAlgCat.{0} ℂ} {n : ℕ}
    (b : BorelMatrix A n) (weight : Fin n → ℤ) : Aˣ := ∏ i, b.diagonal i ^ weight i

private theorem matrixLinear_mul (A : CommAlgCat.{0} ℂ) {n : ℕ}
    (g h : Matrix.GeneralLinearGroup (Fin n) A) :
    matrixLinear A (g * h) = matrixLinear A g ∘ₗ matrixLinear A h := by
  apply LinearMap.ext; intro x
  simp [matrixLinear, Matrix.toLin'_mul]

private theorem matrixLinear_one (A : CommAlgCat.{0} ℂ) {n : ℕ} :
    matrixLinear A (1 : Matrix.GeneralLinearGroup (Fin n) A) = LinearMap.id := by
  apply LinearMap.ext; intro x
  simp [matrixLinear]

private theorem piScalarRight_symm_eq_sum (A : CommAlgCat.{0} ℂ) {n : ℕ} (w : Fin n → A) :
    (TensorProduct.piScalarRight ℂ A A (Fin n)).symm w =
      ∑ j, w j • ((1 : A) ⊗ₜ[ℂ] (Pi.single j (1 : ℂ) : Fin n → ℂ)) := by
  conv_lhs => rw [pi_eq_sum_univ' w]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← TensorProduct.piScalarRight_symm_single ℂ A A (Fin n) (1 : A) j, ← map_smul]

/-- An upper triangular invertible matrix maps each coordinate subspace into itself. -/
private theorem upper_map_le (A : CommAlgCat.{0} ℂ) {n : ℕ}
    (M : Matrix.GeneralLinearGroup (Fin n) A)
    (hM : ∀ i j : Fin n, j < i → (M : Matrix (Fin n) (Fin n) A) i j = 0) (d : Fin (n + 1)) :
    (coordinateSubmodule A n 1 d).map (matrixLinear A M) ≤ coordinateSubmodule A n 1 d := by
  rw [Submodule.map_le_iff_le_comap, coordinateSubmodule, Submodule.span_le]
  rintro v ⟨i, hi, rfl⟩
  simp only [Equiv.Perm.coe_one, id_eq, SetLike.mem_coe, Submodule.mem_comap]
  have he : TensorProduct.piScalarRight ℂ A A (Fin n) ((1 : A) ⊗ₜ[ℂ] (Pi.single i (1 : ℂ))) =
      Pi.single i (1 : A) := by
    rw [← TensorProduct.piScalarRight_symm_single ℂ A A (Fin n) (1 : A) i,
      LinearEquiv.apply_symm_apply]
  have hval : matrixLinear A M ((1 : A) ⊗ₜ[ℂ] (Pi.single i (1 : ℂ))) =
      ∑ j, (M : Matrix (Fin n) (Fin n) A) j i •
        ((1 : A) ⊗ₜ[ℂ] (Pi.single j (1 : ℂ) : Fin n → ℂ)) := by
    simp only [matrixLinear, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
    rw [he, Matrix.toLin'_apply, Matrix.mulVec_single_one, piScalarRight_symm_eq_sum]
    rfl
  rw [hval]
  refine Submodule.sum_mem _ fun j _ => ?_
  by_cases hj : j.val < d.val
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, by simp⟩)
  · have hij : i < j := by
      rw [Fin.lt_def]; omega
    rw [hM j i hij, zero_smul]
    exact Submodule.zero_mem _

/-- An upper triangular invertible matrix preserves each coordinate subspace. -/
private theorem borel_map_eq (A : CommAlgCat.{0} ℂ) {n : ℕ} (b : BorelMatrix A n)
    (d : Fin (n + 1)) :
    (coordinateSubmodule A n 1 d).map (matrixLinear A b.matrix) =
      coordinateSubmodule A n 1 d := by
  have hb : (b.matrix : Matrix (Fin n) (Fin n) A).BlockTriangular id :=
    fun i j hij => b.upper i j hij
  have hbinv : ∀ i j : Fin n, j < i → ((b.matrix⁻¹ : Matrix.GeneralLinearGroup (Fin n) A) :
      Matrix (Fin n) (Fin n) A) i j = 0 := by
    have : Invertible (b.matrix : Matrix (Fin n) (Fin n) A) := Units.invertible b.matrix
    intro i j hij
    rw [Matrix.coe_units_inv]
    exact Matrix.blockTriangular_inv_of_blockTriangular hb hij
  refine le_antisymm (upper_map_le A b.matrix b.upper d) ?_
  calc coordinateSubmodule A n 1 d
      = ((coordinateSubmodule A n 1 d).map (matrixLinear A b.matrix⁻¹)).map
          (matrixLinear A b.matrix) := by
        rw [← Submodule.map_comp, ← matrixLinear_mul, mul_inv_cancel, matrixLinear_one,
          Submodule.map_id]
    _ ≤ (coordinateSubmodule A n 1 d).map (matrixLinear A b.matrix) :=
        Submodule.map_mono (upper_map_le A _ hbinv d)

/-- Changing an adapted frame by an upper triangular matrix gives an adapted frame. -/
theorem isAdaptedFrame_mul_borel (A : CommAlgCat.{0} ℂ) {n : ℕ}
    {F : AffineFlag A n (fullShape n)} {g : Matrix.GeneralLinearGroup (Fin n) A}
    (hg : IsAdaptedFrame A F g) (b : BorelMatrix A n) : IsAdaptedFrame A F (g * b.matrix) := by
  intro d
  rw [hg d, matrixLinear_mul, Submodule.map_comp, borel_map_eq]

/-- Actual scalar multiplication on the affine structure sheaf, obtained
by applying native tilde to multiplication on A. -/
def scalarUnit (A : CommAlgCat.{0} ℂ) (c : A) :
    structureModule (affineScheme A).left ⟶ structureModule (affineScheme A).left :=
  (tildeSelf (R := CommRingCat.of A)).inv ≫
    (tilde.functor (CommRingCat.of A)).map
      (ModuleCat.ofHom (Algebra.lsmul A A A c)) ≫
        (tildeSelf (R := CommRingCat.of A)).hom

/-- Full actual frame, scalar and base-change normalizations of the line.
Changing an adapted frame `g` by an upper triangular matrix `b` needs no separate
adaptedness hypothesis: `g * b` is adapted whenever `g` is (`isAdaptedFrame_mul_borel`). -/
structure WeightLine {n : ℕ} (F : FlagSchemeModel n (fullShape n)) (weight : Fin n → ℤ) where
  object : F.scheme.left.Modules
  line : IsLineBundle object
  frame : ∀ (A : CommAlgCat.{0} ℂ) (f : affineScheme A ⟶ F.scheme)
      (g : Matrix.GeneralLinearGroup (Fin n) A), IsAdaptedFrame A (F.points A f) g →
    Section ((Scheme.Modules.pullback f.left).obj object)
  frame_iso : ∀ A f g hg, IsIso (frame A f g hg)
  change_frame : ∀ (A : CommAlgCat.{0} ℂ) (f : affineScheme A ⟶ F.scheme)
      (g : Matrix.GeneralLinearGroup (Fin n) A) (hg : IsAdaptedFrame A (F.points A f) g)
      (b : BorelMatrix A n),
    frame A f (g * b.matrix) (isAdaptedFrame_mul_borel A hg b) =
      scalarUnit A ((weightCharacter b weight)⁻¹ : Aˣ) ≫ frame A f g hg
  baseChange : ∀ {A B : CommAlgCat.{0} ℂ} (phi : A ⟶ B) (f : affineScheme A ⟶ F.scheme)
      (g : Matrix.GeneralLinearGroup (Fin n) A) (hg : IsAdaptedFrame A (F.points A f) g)
      (gB : Matrix.GeneralLinearGroup (Fin n) B)
      (hB : IsAdaptedFrame B (F.points B (affineMap phi ≫ f)) gB),
    (∀ i j, gB i j = phi.hom (g i j)) →
    pullbackSection (affineMap phi).left (frame A f g hg) ≫
        (Scheme.Modules.pullbackComp (affineMap phi).left f.left).hom.app object =
      frame B (affineMap phi ≫ f) gB hB

end MathlibExt.AlgebraicGeometry.FlagWeightLineBundles

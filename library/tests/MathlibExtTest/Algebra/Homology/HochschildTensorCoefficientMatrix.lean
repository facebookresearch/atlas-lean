/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Authors: Meta Platforms, Inc. and affiliates.
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.TensorCoefficientAction
public import MathlibExt.Algebra.Homology.Hochschild.ActionHomologyZero
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Tactic

/-!
# Tensor coefficient action on a genuine noncommutative matrix class

The algebra and coefficient bimodule are the two-by-two integer matrices. The actual
Hochschild degree-zero class of the first diagonal matrix unit is detected by native
matrix trace. The tensor coefficient 2 tensor 3 acts with readout six. A doubled-class
embedding is injective, but tensoring it with ZMod2 gives zero while retaining a nonzero
target tensor. Both the original commutator quotient and the native tensor product are used.
-/

noncomputable section

open CategoryTheory
open ModuleCat.Algebra.Hochschild
open scoped TensorProduct BigOperators

namespace MathlibExtTest.HochschildTensorCoefficientMatrix

private abbrev Mat := Matrix (Fin 2) (Fin 2) ℤ
private abbrev H₀ := homology ℤ Mat Mat 0
private abbrev E₁₁ : Mat := Matrix.single 0 0 1
private abbrev E₁₂ : Mat := Matrix.single 0 1 1
private abbrev E₂₁ : Mat := Matrix.single 1 0 1

/-- The original matrix algebra is noncommutative on two actual matrix units. -/
example : E₁₂ * E₂₁ ≠ E₂₁ * E₁₂ := by
  intro h
  have h₀₀ := congrArg (fun X : Mat => X 0 0) h
  norm_num [E₁₂, E₂₁, Matrix.mul_apply, Matrix.single, Fin.sum_univ_two] at h₀₀

private def traceFunctional : Mat →ₗ[ℤ] ℤ := Matrix.traceLinearMap (Fin 2) ℤ ℤ

private lemma trace_vanishes (a m : Mat) :
    traceFunctional (a • m - MulOpposite.op a • m) = 0 := by
  change traceFunctional (a * m - m * a) = 0
  rw [map_sub]
  exact sub_eq_zero.mpr (Matrix.trace_mul_comm a m)

private def readout : H₀ →ₗ[ℤ] ℤ := descZero ℤ Mat Mat traceFunctional trace_vanishes
private def classUnit : H₀ := zeroClassMap ℤ Mat Mat E₁₁

private lemma readout_class (m : Mat) : readout (zeroClassMap ℤ Mat Mat m) = Matrix.trace m :=
  descZero_zeroClassMap ℤ Mat Mat traceFunctional trace_vanishes m

private lemma classUnit_readout : readout classUnit = 1 := by
  rw [classUnit, readout_class]
  exact Matrix.trace_single_eq_same 0 (1 : ℤ)

private theorem classUnit_ne_zero : classUnit ≠ 0 := by
  intro h
  have hr := classUnit_readout
  rw [h, map_zero] at hr
  exact zero_ne_one hr

private def scalarRepresentation : ℤ →ₐ[ℤ] Module.End ℤ Mat := Algebra.lsmul ℤ ℤ Mat

private lemma scalar_left (s : ℤ) (a m : Mat) :
    scalarRepresentation s (a • m) = a • scalarRepresentation s m :=
  smul_comm s a m

private lemma scalar_right (s : ℤ) (a m : Mat) :
    scalarRepresentation s (MulOpposite.op a • m) =
      MulOpposite.op a • scalarRepresentation s m :=
  smul_comm s (MulOpposite.op a) m

private lemma scalar_commute (s t : ℤ) :
    Commute (scalarRepresentation s) (scalarRepresentation t) := by
  apply LinearMap.ext
  intro m
  exact smul_comm s t m

local instance tensorClassModule : Module (ℤ ⊗[ℤ] ℤ) H₀ :=
  tensorCoefficientHomologyModule scalarRepresentation scalarRepresentation scalar_commute
    scalar_left scalar_right scalar_left scalar_right 0

private lemma tensorClass_formula (s t : ℤ) (m : Mat) :
    (s ⊗ₜ[ℤ] t) • zeroClassMap ℤ Mat Mat m =
      zeroClassMap ℤ Mat Mat (s • (t • m)) := by
  let classMap : Mat →ₗ[ℤ] H₀ := zeroClassMap ℤ Mat Mat
  let scalarModule : Module ℤ H₀ :=
    coefficientHomologyModule scalarRepresentation.toRingHom scalar_left scalar_right 0
  have htensor : (s ⊗ₜ[ℤ] t) • classMap m =
      scalarModule.smul s (scalarModule.smul t (classMap m)) :=
    tensorCoefficientHomology_tmul scalarRepresentation scalarRepresentation scalar_commute
      scalar_left scalar_right scalar_left scalar_right 0 s t (classMap m)
  have hsmul (r : ℤ) (x : Mat) : scalarModule.smul r (classMap x) = classMap (r • x) :=
    Eq.trans (int_smul_eq_zsmul scalarModule r (classMap x)) (map_zsmul classMap r x).symm
  exact Eq.trans htensor
    (Eq.trans (congrArg (scalarModule.smul s) (hsmul t m)) (hsmul s (t • m)))

/-- The tensor coefficient acts on the original matrix class with nonzero readout six. -/
example : readout (((2 : ℤ) ⊗ₜ[ℤ] (3 : ℤ)) • classUnit) = 6 ∧
    (((2 : ℤ) ⊗ₜ[ℤ] (3 : ℤ)) • classUnit) ≠ 0 := by
  have hr : readout (((2 : ℤ) ⊗ₜ[ℤ] (3 : ℤ)) • classUnit) = 6 := by
    rw [classUnit, tensorClass_formula, readout_class]
    norm_num [Matrix.trace_smul, E₁₁, Matrix.trace_single_eq_same, zsmul_eq_mul]
  refine ⟨hr, ?_⟩
  intro h
  rw [h, map_zero] at hr
  norm_num at hr

private def classEmbedding : ℤ →ₗ[ℤ] H₀ where
  toFun n := n • classUnit
  map_add' n m := add_zsmul classUnit n m
  map_smul' s n :=
    Eq.trans (mul_zsmul classUnit s n)
      (int_smul_eq_zsmul (inferInstance : Module ℤ H₀) s (n • classUnit)).symm

private def doubledClass : ℤ →ₗ[ℤ] H₀ := classEmbedding.comp (2 • LinearMap.id)

private lemma doubledClass_readout (n : ℤ) : readout (doubledClass n) = 2 * n := by
  change readout ((2 * n) • classUnit) = 2 * n
  exact Eq.trans (map_zsmul readout (2 * n) classUnit)
    (Eq.trans (congrArg (fun r : ℤ => (2 * n) • r) classUnit_readout) (mul_one (2 * n)))

/-- The doubled original class map is injective over the integers. -/
private theorem doubledClass_injective : Function.Injective doubledClass := by
  intro n m h
  have hr := congrArg readout h
  rw [doubledClass_readout, doubledClass_readout] at hr
  omega

private def tensorDoubledClass : ZMod 2 ⊗[ℤ] ℤ →ₗ[ℤ] ZMod 2 ⊗[ℤ] H₀ :=
  TensorProduct.map (LinearMap.id : ZMod 2 →ₗ[ℤ] ZMod 2) doubledClass

/-- The actual nonflat tensor functor kills the doubled original class map. -/
private theorem tensorDoubledClass_zero : tensorDoubledClass = 0 := by
  apply LinearMap.ext
  intro z
  change tensorDoubledClass z = 0
  induction z using TensorProduct.inductionOn with
  | tmul a n =>
      change TensorProduct.map (LinearMap.id : ZMod 2 →ₗ[ℤ] ZMod 2) doubledClass
        (a ⊗ₜ[ℤ] n) = 0
      rw [TensorProduct.map_tmul, LinearMap.id_apply]
      change a ⊗ₜ[ℤ] ((2 * n) • classUnit) = 0
      let x : H₀ := n • classUnit
      have htwo : ((2 : ℤ) : ZMod 2) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd 2 2).mpr (dvd_refl (2 : ℤ))
      have ha : (2 : ℤ) • a = 0 :=
        Eq.trans (Int.cast_smul_eq_zsmul (ZMod 2) 2 a).symm
          (Eq.trans (congrArg (fun r : ZMod 2 => r • a) htwo) (zero_smul (ZMod 2) a))
      have hright : a ⊗ₜ[ℤ] ((2 * n) • classUnit) = (2 : ℤ) • (a ⊗ₜ[ℤ] x) :=
        Eq.trans (congrArg (fun y : H₀ => a ⊗ₜ[ℤ] y) (mul_zsmul classUnit 2 n))
          (map_zsmul (TensorProduct.mk ℤ (ZMod 2) H₀ a) 2 x)
      have hleft : ((2 : ℤ) • a) ⊗ₜ[ℤ] x = (2 : ℤ) • (a ⊗ₜ[ℤ] x) :=
        map_zsmul ((TensorProduct.mk ℤ (ZMod 2) H₀).flip x) 2 a
      exact Eq.trans (Eq.trans hright hleft.symm)
        (Eq.trans (congrArg (fun b : ZMod 2 => b ⊗ₜ[ℤ] x) ha)
          (TensorProduct.zero_tmul (ZMod 2) x))
  | add x y hx hy => rw [map_add, hx, hy, zero_add]

/-- The target tensor retains a nonzero original matrix class, detected by trace. -/
private theorem tensorClassUnit_ne_zero : (1 : ZMod 2) ⊗ₜ[ℤ] classUnit ≠ 0 := by
  intro h
  let tr := (TensorProduct.rid ℤ (ZMod 2)).toLinearMap.comp
    (TensorProduct.map (LinearMap.id : ZMod 2 →ₗ[ℤ] ZMod 2) readout)
  have ht := congrArg tr h
  norm_num [tr, LinearMap.comp_apply, TensorProduct.map_tmul,
    classUnit_readout, TensorProduct.rid_tmul] at ht

private lemma tensorSourceUnit_ne_zero : (1 : ZMod 2) ⊗ₜ[ℤ] (1 : ℤ) ≠ 0 := by
  intro h
  have hr := congrArg (TensorProduct.rid ℤ (ZMod 2)) h
  norm_num [TensorProduct.rid_tmul] at hr

/-- The killed coefficient map loses injectivity on its actual nonzero tensor source. -/
private theorem tensorDoubledClass_not_injective : ¬ Function.Injective tensorDoubledClass := by
  intro h
  apply tensorSourceUnit_ne_zero
  apply h
  rw [tensorDoubledClass_zero]
  rfl

/-- The noncommutative-algebra class and nonflat-loss conclusions retain the actual maps. -/
example : classUnit ≠ 0 ∧ Function.Injective doubledClass ∧ tensorDoubledClass = 0 ∧
    ¬ Function.Injective tensorDoubledClass ∧ (1 : ZMod 2) ⊗ₜ[ℤ] classUnit ≠ 0 :=
  ⟨classUnit_ne_zero, doubledClass_injective, tensorDoubledClass_zero,
    tensorDoubledClass_not_injective, tensorClassUnit_ne_zero⟩

end MathlibExtTest.HochschildTensorCoefficientMatrix

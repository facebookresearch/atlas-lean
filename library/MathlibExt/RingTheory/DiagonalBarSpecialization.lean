/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RingTheory.DiagonalBarResolution
public import MathlibExt.RingTheory.DualHKRBarHomology
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Specializing the two-sided bar to the diagonal

Let `A` be a commutative algebra over a field `k`. Extending scalars along multiplication
`A ⊗[k] A → A` identifies each three-term row of the two-sided bar resolution in positive middle
degree with the corresponding Hochschild bar row. Its homology is the `A`-module of cycles
modulo boundaries.
-/

@[expose] public noncomputable section

namespace MathlibExt.RingTheory.DualHochschildForms

open CategoryTheory
open scoped TensorProduct
universe u
variable (k A : Type u) [Field k] [CommRing A] [Algebra k A]

local notation "E" => A ⊗[k] A
local notation "μ" => AlgHom.toRingHom (Algebra.TensorProduct.lmul' (S := A) k : E →ₐ[k] A)
local notation "F" => ModuleCat.extendScalars μ

attribute [local instance] DiagonalBar.diagonalAlgebra DiagonalBar.diagonalTower

private abbrev termEquiv (n : ℕ) :=
  TensorProduct.AlgebraTensorModule.cancelBaseChange k E A A (TensorPower k n A)

private theorem baseChange_d (n : ℕ) :
    (termEquiv k A n).toLinearMap ∘ₗ (DiagonalBar.differential k A n).baseChange A ∘ₗ
        (termEquiv k A (n + 1)).symm.toLinearMap = barBoundary k A n := by
  apply LinearMap.restrictScalars_injective k
  apply TensorProduct.ext'
  intro a v
  let d := (termEquiv k A n).toLinearMap ∘ₗ (DiagonalBar.differential k A n).baseChange A ∘ₗ
    (termEquiv k A (n + 1)).symm.toLinearMap
  let ins := TensorProduct.mk k A (TensorPower k (n + 1) A) a
  suffices h : (d.restrictScalars k).comp ins = ((barBoundary k A n).restrictScalars k).comp ins
    from LinearMap.congr_fun h v
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro x
  change termEquiv k A n ((DiagonalBar.differential k A n).baseChange A
    ((termEquiv k A (n + 1)).symm (a ⊗ₜ[k] PiTensorProduct.tprod k x))) =
    barBoundary k A n (a ⊗ₜ[k] PiTensorProduct.tprod k x)
  simp only [termEquiv, TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul,
    LinearMap.baseChange_tmul, DiagonalBar.differential_tmul, barBoundary_tmul, one_mul,
    TensorProduct.tmul_add, TensorProduct.tmul_sum, ← TensorProduct.tmul_smul, map_add, map_sum,
    TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, one_smul]
  have hact (b c : A) : (b ⊗ₜ[k] c) • a = (b * c) * a := by
    change μ (b ⊗ₜ[k] c) * a = _
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.lmul'_apply_tmul]
  simp only [hact, mul_one, one_mul, mul_comm _ a]

private theorem term_naturality (n : ℕ) :
    (termEquiv k A (n + 1)).toModuleIso.hom ≫ ModuleCat.ofHom (barBoundary k A n) =
      (F).map (ModuleCat.ofHom (DiagonalBar.differential k A n)) ≫
        (termEquiv k A n).toModuleIso.hom := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  obtain ⟨w, rfl⟩ := (termEquiv k A (n + 1)).symm.surjective v
  change barBoundary k A n (termEquiv k A (n + 1) ((termEquiv k A (n + 1)).symm w)) = _
  rw [LinearEquiv.apply_symm_apply]
  exact (LinearMap.congr_fun (baseChange_d k A n) w).symm

/-- Two consecutive differentials of the coefficient bar at positive middle degree. -/
def coefficientRow (n : ℕ) : ShortComplex (ModuleCat A) :=
  ShortComplex.mk (ModuleCat.ofHom (barBoundary k A (n + 1))) (ModuleCat.ofHom (barBoundary k A n))
    (by apply ModuleCat.hom_ext; exact LinearMap.ext fun v ↦ barBoundary_mem_cycles k A (n + 1) v)

/-- The row homology is the explicit `A`-module of bar cycles modulo boundaries. -/
def coefficientRowHomologyIso (n : ℕ) : (coefficientRow k A n).homology ≅
    ModuleCat.of A (BarHomology k A (n + 1)) := by
  let Q := coefficientRow k A n
  let e := Submodule.quotEquivOfEq (R := A) (M := LinearMap.ker (barBoundary k A n))
    (LinearMap.range Q.moduleCatToCycles) (boundariesInCycles k A (n + 1))
    (by apply LinearMap.range_codRestrict)
  exact Q.moduleCatHomologyIso ≪≫ e.toModuleIso

/-- Applying multiplication to the two-sided bar gives the coefficient bar on three consecutive
terms, including both of the outer faces. -/
theorem nonempty_diagonalRowIso (n : ℕ) : Nonempty
    ((((DiagonalBar.complex k A).sc' (n + 2) (n + 1) n).map F) ≅ coefficientRow k A n) := by
  refine ⟨?_⟩
  refine ShortComplex.isoMk (termEquiv k A (n + 2)).toModuleIso
    (termEquiv k A (n + 1)).toModuleIso (termEquiv k A n).toModuleIso ?_ ?_
  · change _ = (F).map ((DiagonalBar.complex k A).d (n + 2) (n + 1)) ≫ _
    rw [DiagonalBar.complex_d]
    exact term_naturality k A (n + 1)
  · change _ = (F).map ((DiagonalBar.complex k A).d (n + 1) n) ≫ _
    rw [DiagonalBar.complex_d]
    exact term_naturality k A n

end MathlibExt.RingTheory.DualHochschildForms

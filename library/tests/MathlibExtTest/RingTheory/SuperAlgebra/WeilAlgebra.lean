/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.RingTheory.SuperAlgebra.WeilAlgebra
import MathlibExt.LinearAlgebra.ExteriorAlgebra.Parity
import MathlibExt.LinearAlgebra.ExteriorAlgebra.Coalgebra
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.NormNum

noncomputable section

namespace MathlibExtTest.SuperWeil

abbrev D := TrivSqZeroExt ℚ ℚ

def augmentation : D →ₐ[ℚ] ℚ := TrivSqZeroExt.fstHom ℚ ℚ ℚ

@[simp]
lemma augmentation_apply (x : D) : augmentation x = x.fst := rfl

local instance : Module.Finite ℚ D := by
  change Module.Finite ℚ (ℚ × ℚ)
  infer_instance

lemma kernel_product (x : Fin 2 → D) (hx : ∀ i, augmentation (x i) = 0) :
    (List.ofFn x).prod = 0 := by
  have h0 : (x 0).fst = 0 := by simpa using hx 0
  have h1 : (x 1).fst = 0 := by simpa using hx 1
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
  ext <;> simp [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, h0, h1]

def coefficients : SuperWeilAlgebra ℚ D where
  super := SuperCommAlgebra.ofCommRing ℚ D
  augmentation := augmentation
  augmentation_parity _ := rfl
  moduleFinite := inferInstance
  order := 1
  kernel_products := kernel_product

example : coefficients.order = 1 := rfl

example : augmentation (TrivSqZeroExt.inr (1 : ℚ)) = 0 := by simp

example : TrivSqZeroExt.inr (1 : ℚ) ≠ (0 : D) := by
  intro h
  have h' := congrArg TrivSqZeroExt.snd h
  norm_num at h'

example : (TrivSqZeroExt.inr (1 : ℚ) : D) ^ (coefficients.order + 1) = 0 :=
  coefficients.pow_eq_zero (by simp [coefficients])

example : IsNilpotent (TrivSqZeroExt.inr (1 : ℚ) : D) :=
  coefficients.nilpotent_ker _ (by simp [coefficients])

example : augmentation.augmentationIdealFiltration 0 = ⊤ :=
  augmentation.augmentationIdealFiltration_zero

example : augmentation.augmentationIdealFiltration 1 =
    LinearMap.ker augmentation.toLinearMap ^ 1 :=
  augmentation.augmentationIdealFiltration_eq_kernel_pow one_ne_zero

example : augmentation.augmentationIdealFiltration 1 *
    augmentation.augmentationIdealFiltration 1 ≤ augmentation.augmentationIdealFiltration 2 :=
  augmentation.augmentationIdealFiltration_mul_le 1 1

example : (RingHom.ker augmentation.toRingHom) ^ 2 = ⊥ :=
  augmentation.augmentationIdeal_pow_eq_bot 1 kernel_product

example : augmentation.augmentationIdealFiltration 2 = ⊥ :=
  coefficients.filtration_eq_bot (by decide)

example : LinearMap.ker augmentation.toLinearMap ^ 2 = ⊥ :=
  (Submodule.pow_eq_bot_iff_ordered_products _ 2).mpr
    (fun x hx ↦ kernel_product x (fun i ↦ LinearMap.mem_ker.mp (hx i)))

example (f : D →ₐ[ℚ] ℚ) : f = (Algebra.ofId ℚ ℚ).comp augmentation :=
  augmentation.eq_scalarAugmentation_of_nilpotent_ker
    (fun x hx ↦ coefficients.nilpotent_ker x hx) f

-- This consumer does not assume a field, finiteness or a parity structure.
example {R A B : Type*} [CommRing R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] [IsReduced B] (ε : A →ₐ[R] R)
    (h : ∀ x, ε x = 0 → IsNilpotent x) (f : A →ₐ[R] B) :
    f = (Algebra.ofId R B).comp ε := ε.eq_scalarAugmentation_of_nilpotent_ker h f

end MathlibExtTest.SuperWeil

namespace MathlibExtTest.GrassmannWeil

open scoped TensorProduct

abbrev V := Fin 2 → ℚ
abbrev E := ExteriorAlgebra ℚ V

def ε : E →ₐ[ℚ] ℚ := ExteriorAlgebra.algebraMapInv

local notation "P" => LinearMap.range (ExteriorAlgebra.ι ℚ : V →ₗ[ℚ] E)
local notation "J" => (P ⊔ P ^ 2 : Submodule ℚ E)

local instance : Module.Finite ℚ E :=
  Module.Finite.of_basis (Pi.basisFun ℚ (Fin 2)).ExteriorAlgebra

lemma power_eq_bot {n : ℕ} (hn : 3 ≤ n) : P ^ n = ⊥ := by
  apply Submodule.finrank_eq_zero.mp
  change Module.finrank ℚ (⋀[ℚ]^n V) = 0
  rw [exteriorPower.finrank_eq, Module.finrank_fin_fun]
  exact Nat.choose_eq_zero_of_lt (by omega)

lemma augmentation_pow_zero {n : ℕ} (hn : n ≠ 0) {x : E} (hx : x ∈ P ^ n) : ε x = 0 := by
  cases n with
  | zero => exact (hn rfl).elim
  | succ n =>
      rw [_root_.pow_succ] at hx
      induction hx using Submodule.mul_induction_on' with
      | mem_mul_mem x hx y hy =>
          obtain ⟨v, rfl⟩ := hy
          simp [ε]
      | add x y hx hy ihx ihy => rw [map_add, ihx, ihy, add_zero]

lemma residue_mem (x : E) : x - algebraMap ℚ E (ε x) ∈ J := by
  induction x using DirectSum.Decomposition.inductionOn (fun n : ℕ ↦ ⋀[ℚ]^n V) with
  | zero => simp
  | homogeneous a =>
      rename_i n
      cases n with
      | zero =>
          have ha : (a : E) ∈ (1 : Submodule ℚ E) := by
            simpa only [ExteriorAlgebra.exteriorPower, pow_zero] using a.property
          obtain ⟨r, hr⟩ := Submodule.mem_one.mp ha
          rw [← hr]
          simp
      | succ n =>
          have ha : (a : E) ∈ P ^ (n + 1) := a.property
          have hε : ε (a : E) = 0 := augmentation_pow_zero (Nat.succ_ne_zero n) ha
          rw [hε, map_zero, sub_zero]
          cases n with
          | zero =>
              have hm : (a : E) ∈ P := by simpa only [zero_add, pow_one] using ha
              exact (show P ≤ J from le_sup_left) hm
          | succ n =>
              cases n with
              | zero => exact (show P ^ 2 ≤ J from le_sup_right) ha
              | succ n =>
                  have hP := power_eq_bot (n := n + 3) (by omega)
                  have hzero : (a : E) = 0 := by
                    simpa only [hP, Submodule.mem_bot] using ha
                  simp only [hzero, Submodule.zero_mem]
  | add x y hx hy =>
      have h : (x + y) - algebraMap ℚ E (ε (x + y)) =
          (x - algebraMap ℚ E (ε x)) + (y - algebraMap ℚ E (ε y)) := by
        rw [map_add, map_add]
        abel
      rw [h]
      exact Submodule.add_mem J hx hy

lemma kernel_pow_three : LinearMap.ker ε.toLinearMap ^ 3 = ⊥ := by
  have h3 : P ^ 3 = ⊥ := power_eq_bot (by decide)
  have h4 : P ^ 4 = ⊥ := power_eq_bot (by decide)
  have hPP : P * P = P ^ 2 := (pow_two P).symm
  have hP2 : P * P ^ 2 = ⊥ := (_root_.pow_succ' P 2).symm.trans h3
  have h2P : P ^ 2 * P = ⊥ := (_root_.pow_succ P 2).symm.trans h3
  have h22 : P ^ 2 * P ^ 2 = ⊥ := (_root_.pow_add P 2 2).symm.trans h4
  have hJ2 : J ^ 2 = P ^ 2 := by
    rw [pow_two]
    change (P ⊔ P ^ 2) * (P ⊔ P ^ 2) = P ^ 2
    rw [Submodule.sup_mul, Submodule.mul_sup, Submodule.mul_sup, hPP, hP2, h2P, h22]
    simp
  have hJ3 : J ^ 3 = ⊥ := by
    rw [_root_.pow_succ, hJ2]
    change P ^ 2 * (P ⊔ P ^ 2) = ⊥
    rw [Submodule.mul_sup, h2P, h22]
    simp
  have hK : LinearMap.ker ε.toLinearMap ≤ J := by
    intro x hx
    have hε : ε x = 0 := LinearMap.mem_ker.mp hx
    simpa only [hε, map_zero, sub_zero] using residue_mem x
  exact le_antisymm ((pow_le_pow_left' hK 3).trans hJ3.le) bot_le

lemma ordered_products (x : Fin 3 → E) (hx : ∀ i, ε (x i) = 0) :
    (List.ofFn x).prod = 0 :=
  (Submodule.pow_eq_bot_iff_ordered_products (LinearMap.ker ε.toLinearMap) 3).mp
    kernel_pow_three x (fun i ↦ LinearMap.mem_ker.mpr (hx i))

/-- A concrete Grassmann coefficient algebra on two genuine odd generators,
with the literal native augmentation and exact stored order two. -/
def coefficients : SuperWeilAlgebra ℚ E where
  super := ExteriorAlgebra.paritySuperCommAlgebra
  augmentation := ε
  augmentation_parity x := ExteriorAlgebra.algebraMapInv_involute ℚ V x
  moduleFinite := inferInstance
  order := 2
  kernel_products := ordered_products

def oddGenerator (i : Fin 2) : E := ExteriorAlgebra.ι ℚ (Pi.basisFun ℚ (Fin 2) i)

example : coefficients.order = 2 := rfl

example (i : Fin 2) : coefficients.super.parity (oddGenerator i) = -oddGenerator i :=
  CliffordAlgebra.involute_ι _

example (i : Fin 2) : coefficients.augmentation (oddGenerator i) = 0 :=
  ExteriorAlgebra.algebraMapInv_ι ℚ V _

example : oddGenerator 0 ≠ 0 := by
  intro h
  have hv : Pi.basisFun ℚ (Fin 2) 0 = (0 : V) :=
    (ExteriorAlgebra.ι_eq_zero_iff (R := ℚ) (Pi.basisFun ℚ (Fin 2) 0)).mp h
  exact (Pi.basisFun ℚ (Fin 2)).ne_zero 0 hv

example (x : Fin 3 → E) (hx : ∀ i, coefficients.augmentation (x i) = 0) :
    (List.ofFn x).prod = 0 := coefficients.kernel_products x hx

end MathlibExtTest.GrassmannWeil

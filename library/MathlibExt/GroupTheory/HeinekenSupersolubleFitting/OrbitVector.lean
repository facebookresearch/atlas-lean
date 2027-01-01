/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.OrbitWord
public import Mathlib.GroupTheory.NoncommPiCoprod

/-!
# A five-coordinate calculation detecting the mixed word upstairs
-/

@[expose] public section

namespace HeinekenWitness.Orbit

open Subgroup hiding commutator
open scoped commutatorElement

variable {G : Type*} [Group G]

/-- The difference between the image of `x` under the operator and `x` itself. -/
def shiftSeed (a : MulAut G) (x : G) : G := a x * x⁻¹

/-- The ordered product of five entries with successive weights given by powers of three. -/
def five (x₀ x₁ x₂ x₃ x₄ : G) := x₀ * x₁ ^ 3 * x₂ ^ 9 * x₃ ^ 27 * x₄ ^ 81

/-- Place `p` in the next coordinate of a five-cycle and `p⁻¹` in the present coordinate. -/
def edge {L : Type*} [Group L] (i : Fin 5) (p : L) : Fin 5 → L :=
  Pi.mulSingle (i + 1) p * (Pi.mulSingle i p)⁻¹

/-- The weighted product of all five edge vectors based on a single element of `P`. -/
def vector (p : P) := five (edge 0 p) (edge 1 p) (edge 2 p) (edge 3 p) (edge 4 p)

/-- The zeroth coordinate of the triple commutator used in the five-cycle test. -/
def t₀ : P := ⁅⁅b ^ 80, c ^ 80⁆, c⁻¹⁆
/-- The first coordinate of that triple commutator. -/
def t₁ : P := ⁅⁅(b⁻¹) ^ 2, (c⁻¹) ^ 2⁆, c⁆

private theorem at0 (x : P) : vector x 0 = x ^ 80 := by
  change (five (edge 0 x (0:Fin 5)) (edge 1 x 0) (edge 2 x 0) (edge 3 x 0) (edge 4 x 0)) = _
  simp only [edge, Pi.mul_apply, Pi.inv_apply]
  simp [five, Pi.mulSingle, Function.update]; group

private theorem at1 (x : P) : vector x 1 = (x⁻¹) ^ 2 := by
  change (five (edge 0 x (1:Fin 5)) (edge 1 x 1) (edge 2 x 1) (edge 3 x 1) (edge 4 x 1)) = _
  simp only [edge, Pi.mul_apply, Pi.inv_apply]
  simp [five, Pi.mulSingle, Function.update]; group

/-- The triple commutator of the weighted vectors with the zeroth edge is supported on coordinates
zero and one, with entries `t₀` and `t₁`. -/
theorem triple_vector : ⁅⁅vector b, vector c⁆, edge 0 c⁆ = Pi.mulSingle 0 t₀ * Pi.mulSingle 1 t₁ :=
    by
  funext i
  change ⁅⁅vector b i, vector c i⁆, edge 0 c i⁆ = Pi.mulSingle (M := fun _ :
    Fin 5 => P) 0 t₀ i * Pi.mulSingle (M := fun _ : Fin 5 => P) 1 t₁ i
  fin_cases i <;> simp [edge, Pi.mulSingle, Function.update, at0, at1, t₀, t₁]

/-- The zeroth triple-commutator coordinate lies in the derived subgroup. -/
theorem t₀_derived : t₀ ∈ _root_.commutator P := commutator_mem_commutator (mem_top _) (mem_top _)
/-- The first triple-commutator coordinate lies in the derived subgroup. -/
theorem t₁_derived : t₁ ∈ _root_.commutator P := commutator_mem_commutator (mem_top _) (mem_top _)

/-- The surviving zeroth coordinate does not commute with `c` in `P`. -/
theorem t₀_noncommute : ¬Commute t₀ c := by
  have hb : b ^ 80 = b ^ 3 := by rw [show 80 = 11 * 7 + 3 by decide, pow_add,
    pow_mul, show b ^ 11 = 1 by decide, one_pow, one_mul]
  have hc : c ^ 80 = (⟨0, 0, 0, 80⟩ : P) := by decide +kernel
  change t₀ * c ≠ c * t₀
  rw [t₀, hb, hc]; decide +kernel

end HeinekenWitness.Orbit

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.LocallyFiniteVarietyLattice.BinaryUnitriangularControl
import Mathlib.Tactic.FinCases

/-!
# Matrices with a common linear functional

For each four-tuple of vectors take an upper unitriangular matrix.
Its four first-superdiagonal entries are evaluations of the same
linear functional on the respective vectors. The functions of this
kind form a finite group, with all corner-valued functions central.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.LocallyFiniteVarietyLattice

open scoped commutatorElement

variable {n : ℕ}

/-- A point at which a label on `n` blocks can be evaluated. -/
abbrev Point (n : ℕ) := Fin 4 → Space n

/-- The first entries of the matrices come from one binary linear functional. -/
def profiles (n : ℕ) : Subgroup (Point n → Upper) where
  carrier := {x | ∃ v : Space n →ₗ[K] K, ∀ p i, (x p).first i = v (p i)}
  one_mem' := ⟨0, fun _ _ => rfl⟩
  mul_mem' := by
    rintro x y ⟨v, hv⟩ ⟨w, hw⟩
    exact ⟨v + w, fun p i => congrArg₂ (· + ·) (hv p i) (hw p i)⟩
  inv_mem' := by
    rintro x ⟨v, hv⟩
    refine ⟨-v, fun p i => ?_⟩
    have h := congrArg (fun a : Upper => a.first i) (inv_mul_cancel (x p))
    rw [Upper.first_mul, Pi.add_apply, hv] at h
    exact eq_neg_of_add_eq_zero_left h

/-- The group of matrices indexed by four-tuples with the first entries
prescribed by a linear functional. -/
abbrev Profile (n : ℕ) := ↥(profiles n)

namespace Profile

/-- The linear functional read from a profile. -/
noncomputable def form (x : Profile n) : Space n →ₗ[K] K := x.property.choose

/-- The chosen functional supplies the first entries at every point. -/
theorem first (x : Profile n) (p : Point n) (i : Fin 4) :
    (x.val p).first i = form x (p i) := x.property.choose_spec p i

/-- Multiplying profiles adds their functionals. -/
theorem form_mul (x y : Profile n) : form (x * y) = form x + form y := by
  apply LinearMap.ext
  intro a
  have he := first (x * y) (fun _ => a) 0
  simpa only [Subgroup.coe_mul, Pi.mul_apply, Upper.first_mul, Pi.add_apply,
    first x, first y, LinearMap.add_apply] using he.symm

/-- Realize a functional with all higher superdiagonals zero. -/
def ofForm (v : Space n →ₗ[K] K) : Profile n :=
  ⟨fun p => ⟨fun i => v (p i), 0, 0, 0, 0, 0, 0⟩, v, fun _ _ => rfl⟩

/-- Reading the first entries recovers the given functional. -/
theorem form_ofForm (v : Space n →ₗ[K] K) : form (ofForm v) = v := by
  apply LinearMap.ext
  intro a
  exact (first (ofForm v) (fun _ => a) 0).symm

/-- Place the value of a label at every point in the top right corner. -/
def cell (t : Label (Space n)) : Profile n :=
  ⟨fun p => Upper.corner (t (p 0) (p 1) (p 2) (p 3)), 0, fun _ _ => rfl⟩

/-- Distinct labels give distinct corner profiles. -/
theorem cell_injective : Function.Injective (cell (n := n)) := by
  intro s t he
  funext a b c d
  exact congrArg (fun x : Profile n => (x.val ![a, b, c, d]).j) he

/-- The zero label gives the identity. -/
theorem cell_zero : cell (0 : Label (Space n)) = 1 := rfl

/-- Adding labels multiplies corner profiles. -/
theorem cell_add (s t : Label (Space n)) : cell (s + t) = cell s * cell t := by
  apply Subtype.ext
  funext p
  exact Upper.corner_add _ _

/-- A corner profile squares to the identity. -/
theorem cell_sq (t : Label (Space n)) : cell t * cell t = 1 := by
  rw [← cell_add, ZModModule.add_self, cell_zero]

/-- Every corner profile commutes with every profile. -/
theorem cell_commute (t : Label (Space n)) (x : Profile n) : Commute (cell t) x := by
  apply Subtype.ext
  funext p
  exact Upper.corner_commute _ _

/-- Every profile has eighth power one. -/
theorem eighth (x : Profile n) : x ^ 8 = 1 := by
  apply Subtype.ext
  funext p
  simpa only [Subgroup.coe_pow, Pi.pow_apply, Subgroup.coe_one, Pi.one_apply] using
    Upper.eighth (x.val p)

/-- Taking a twelfth power realizes the fourth-power label of the functional. -/
theorem twelfth (x : Profile n) : x ^ 12 = cell (fourth (form x)) := by
  rw [pow_add x 8 4, eighth, one_mul]
  apply Subtype.ext
  funext p
  simp only [Subgroup.coe_pow, Pi.pow_apply, Upper.fourth_power, first]
  rfl

private theorem column_eq (x : Fin 4 → Profile n) (L : Space n →ₗ[K] Block)
    (h : ∀ i a, form (x i) a = L a i) (p : Point n) (i : Fin 4) :
    Upper.column ((x 0).val p) ((x 1).val p) ((x 2).val p) ((x 3).val p) i = L (p i) := by
  funext j
  fin_cases j <;> simp [Upper.column, first, h]

/-- With prescribed first entries the nested commutator is the corner
profile of the corresponding substitution in the nested quartic. -/
theorem nest (x : Fin 4 → Profile n) (L : Space n →ₗ[K] Block)
    (h : ∀ i a, form (x i) a = L a i) :
    ⁅x 0, ⁅x 1, ⁅x 2, x 3⁆⁆⁆ = cell (pull nested L) := by
  apply Subtype.ext
  funext p
  let f : Profile n →* Upper := (Pi.evalMonoidHom _ p).comp (profiles n).subtype
  change f ⁅x 0, ⁅x 1, ⁅x 2, x 3⁆⁆⁆ = _
  simp only [map_commutatorElement, Upper.nested_bracket]
  have e (i : Fin 4) : Upper.column (f (x 0)) (f (x 1)) (f (x 2)) (f (x 3)) i = L (p i) :=
    column_eq x L h p i
  rw [e, e, e, e]
  rfl

/-- With prescribed first entries the bracket of two brackets is the
corner profile of the corresponding substitution in the paired quartic. -/
theorem pair (x : Fin 4 → Profile n) (L : Space n →ₗ[K] Block)
    (h : ∀ i a, form (x i) a = L a i) :
    ⁅⁅x 0, x 1⁆, ⁅x 2, x 3⁆⁆ = cell (pull paired L) := by
  apply Subtype.ext
  funext p
  let f : Profile n →* Upper := (Pi.evalMonoidHom _ p).comp (profiles n).subtype
  change f ⁅⁅x 0, x 1⁆, ⁅x 2, x 3⁆⁆ = _
  simp only [map_commutatorElement, Upper.paired_bracket]
  have e (i : Fin 4) : Upper.column (f (x 0)) (f (x 1)) (f (x 2)) (f (x 3)) i = L (p i) :=
    column_eq x L h p i
  rw [e, e, e, e]
  rfl

end Profile

end MathlibExt.GroupTheory.LocallyFiniteVarietyLattice

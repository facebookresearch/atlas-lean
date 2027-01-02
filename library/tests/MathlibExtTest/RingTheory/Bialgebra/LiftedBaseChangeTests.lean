/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Authors: @toskua, Codex
-/

module

import MathlibExt.RingTheory.Bialgebra.BaseChange
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.Algebra.Group.ULift
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.Data.ZMod.Basic

/-!
# Bialgebra scalar extension of a lifted group algebra

The quotient tower is `ℤ → ZMod 12 → ZMod 6`. Its first scalar extension is
nonflat. The lifted group algebra has carrier in `Type 1`. Cancellation
sends a basis element with coefficient seven to the same basis element
with coefficient one. Its counit detects nonzero input and output.
-/

noncomputable section

open scoped TensorProduct

namespace MathlibExtTest.BialgebraBaseChange

private abbrev S := ZMod 12
private abbrev T := ZMod 6

private def quotient : S →+* T := ZMod.castHom (by decide : 6 ∣ 12) T

private instance : Algebra S T := quotient.toAlgebra

private instance : IsScalarTower ℤ S T :=
  IsScalarTower.of_algebraMap_eq (fun z => by
    change (z : T) = quotient (z : S)
    exact (map_intCast quotient z).symm)

private lemma seven_action : (7 : S) • (1 : T) = 1 := by
  change quotient (7 : S) * (1 : T) = 1
  have hq : quotient (7 : S) = (7 : T) := map_natCast quotient 7
  exact (congrArg (fun t : T => t * 1) hq).trans (by decide)

example : ¬ Module.Flat ℤ S := by
  intro h
  letI : Module.Flat ℤ S := h
  letI : Module.IsTorsionFree ℤ S := Module.Flat.isTorsionFree
  have hzero : (12 : ℤ) • (1 : S) = 0 := by decide
  have hbad := (smul_eq_zero.mp hzero).resolve_left (by decide : (12 : ℤ) ≠ 0)
  exact (by decide : (1 : S) ≠ 0) hbad

/-!
## Group-algebra scalar extension with a larger carrier

The group-algebra carrier lies in `Type 1`, while the three scalar rings
lie in `Type 0`. Cancellation sends the coefficient seven to one, and the
counit detects the nonzero image of an integer-exponent basis element.
-/

namespace LiftedGroup

private abbrev G : Type 1 := ULift.{1} (Multiplicative ℤ)
private abbrev A₁ : Type 1 := MonoidAlgebra ℤ G
private abbrev X₁ : Type 1 := T ⊗[S] (S ⊗[ℤ] A₁)
private abbrev Y₁ : Type 1 := T ⊗[ℤ] A₁

private abbrev comparison : X₁ ≃ₐc[T] Y₁ :=
  Bialgebra.TensorProduct.cancelBaseChange ℤ S T A₁

private def basis : A₁ :=
  MonoidAlgebra.single (ULift.up (Multiplicative.ofAdd 1)) 1

private abbrev source : X₁ := (1 : T) ⊗ₜ[S] ((7 : S) ⊗ₜ[ℤ] basis)
private abbrev target : Y₁ := (1 : T) ⊗ₜ[ℤ] basis

/-- Cancellation of a lifted group basis element preserves a counit of one. -/
example : comparison source = target ∧
    Coalgebra.counit (R := T) (comparison source) = 1 ∧
    source ≠ 0 ∧ target ≠ 0 := by
  have hcomparison : comparison source = target := by
    change Bialgebra.TensorProduct.cancelBaseChange ℤ S T A₁
      ((1 : T) ⊗ₜ[S] ((7 : S) ⊗ₜ[ℤ] basis)) = (1 : T) ⊗ₜ[ℤ] basis
    rw [Bialgebra.TensorProduct.cancelBaseChange_tmul, seven_action]
  have hbasis : Coalgebra.counit (R := ℤ) basis = 1 := by
    simp only [basis, MonoidAlgebra.counit_single, Bialgebra.counit_one]
  have htarget : Coalgebra.counit (R := T) target = 1 := by
    change Coalgebra.counit (R := T) ((1 : T) ⊗ₜ[ℤ] basis) = 1
    rw [TensorProduct.counit_tmul, hbasis, Bialgebra.counit_one, one_smul]
  refine ⟨hcomparison, by rw [hcomparison, htarget], ?_, ?_⟩
  · intro h
    have hv := congrArg
      (fun x : X₁ => Coalgebra.counit (R := T) (comparison x)) h
    rw [hcomparison, htarget, map_zero, map_zero] at hv
    exact (by decide : (1 : T) ≠ 0) hv
  · intro h
    have hv := congrArg (Coalgebra.counit (R := T) : Y₁ →ₗ[T] T) h
    rw [htarget, map_zero] at hv
    exact (by decide : (1 : T) ≠ 0) hv

end LiftedGroup

end MathlibExtTest.BialgebraBaseChange

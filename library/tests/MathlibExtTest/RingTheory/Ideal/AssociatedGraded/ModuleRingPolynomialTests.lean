/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.Ideal.AssociatedGraded.Finite
import MathlibExt.RingTheory.Ideal.AssociatedGraded.ModuleRingSelf
import Mathlib.Algebra.Polynomial.Div

/-!
# Total associated graded modules for the polynomial ideal `(X)`

For `R = ℤ[X]` and `I = (X)`, the degree-one symbol of `X` acts on the module initial
form of `X` to give the degree-two initial form of `X²`. The regular-module comparison
sends this class to the ring symbol of the same polynomial. Its coefficient of `X²`
detects nonvanishing modulo `I³`.
-/

noncomputable section

open scoped DirectSum Pointwise

namespace MathlibExtTest.AssociatedGradedModuleRing

private abbrev R := Polynomial ℤ
private abbrev X : R := Polynomial.X
private abbrev I : Ideal R := Ideal.span {X}
private abbrev G := I.adicAssociatedGraded
private abbrev M := I.AssociatedGradedModule R

private lemma powerRep_mem (n : ℕ) : X ^ n ∈ I ^ n := by
  rw [I, Ideal.span_singleton_pow]
  exact Ideal.mem_span_singleton_self _

private def ringRep (n : ℕ) : (I ^ n : Ideal R) :=
  ⟨X ^ n, powerRep_mem n⟩

private def moduleRep (n : ℕ) : ↥(I ^ n • (⊤ : Submodule R R)) :=
  ⟨X ^ n, by
    simpa only [smul_eq_mul, mul_one] using
      (Submodule.smul_mem_smul (powerRep_mem n)
        (Submodule.mem_top : (1 : R) ∈ (⊤ : Submodule R R)))⟩

private def ringClass (n : ℕ) : G :=
  DirectSum.of I.adicGradedPiece n (I.adicSymbol n (ringRep n))

private def moduleClass (n : ℕ) : M :=
  DirectSum.of (I.AssociatedGradedModulePiece R) n (I.initialFormModule R n (moduleRep n))

private lemma ringClass_two_ne_zero : ringClass 2 ≠ 0 := by
  intro h
  have hIncl : DirectSum.of I.adicGradedPiece 2 (I.adicSymbol 2 (ringRep 2)) =
      DirectSum.of I.adicGradedPiece 2 0 :=
    h.trans ((DirectSum.of I.adicGradedPiece 2).map_zero).symm
  have hz := DirectSum.of_injective (β := I.adicGradedPiece) 2 hIncl
  have hm := (I.adicSymbol_eq_zero_iff 2 (ringRep 2)).mp hz
  change X ^ 2 ∈ I ^ 3 at hm
  have hp : X ^ 2 ∈ (Ideal.span {X ^ 3} : Ideal R) := by
    simpa only [I, Ideal.span_singleton_pow] using hm
  have hdiv : X ^ 3 ∣ X ^ 2 := Ideal.mem_span_singleton.mp hp
  have hzero := (Polynomial.X_pow_dvd_iff.mp hdiv) 2 (by decide)
  have hone : (X ^ 2).coeff 2 = (1 : ℤ) := Polynomial.coeff_X_pow_self 2
  exact one_ne_zero (hone.symm.trans hzero)

/-- The regular-module equivalence preserves the specified nonzero degree-two polynomial class. -/
example : I.associatedGradedModuleSelfEquivTotal (moduleClass 2) = ringClass 2 ∧
    moduleClass 2 ≠ 0 := by
  have h : I.associatedGradedModuleSelfEquivTotal (moduleClass 2) = ringClass 2 := by
    have hrep (hz : (ringRep 2 : R) ∈ I ^ 2 • (⊤ : Submodule R R)) :
        (⟨(ringRep 2 : R), hz⟩ : ↥(I ^ 2 • (⊤ : Submodule R R))) = moduleRep 2 :=
      Subtype.ext rfl
    simpa only [moduleClass, ringClass, hrep] using
      (I.associatedGradedModuleSelfEquivTotal_initialFormModule 2 (ringRep 2))
  refine ⟨h, ?_⟩
  intro he
  have hz : I.associatedGradedModuleSelfEquivTotal (moduleClass 2) = 0 :=
    (congrArg (I.associatedGradedModuleSelfEquivTotal) he).trans (map_zero _)
  exact ringClass_two_ne_zero (h.symm.trans hz)

/-- Multiplication by the symbol of `X` raises the module class of `X` to the class of `X²`. -/
example : ringClass 1 • moduleClass 1 = moduleClass 2 := by
  unfold ringClass moduleClass
  rw [I.associatedGradedModule_of_smul_of, I.associatedGradedModuleSMul_initialForm]
  apply congrArg (DirectSum.of (I.AssociatedGradedModulePiece R) 2)
  apply congrArg (I.initialFormModule R 2)
  apply Subtype.ext
  change X ^ 1 * X ^ 1 = X ^ 2
  simp only [pow_one, pow_two]

/-- The induced total map for scalar multiplication by two preserves the original degree. -/
example :
    I.associatedGradedModuleMapTotal ((2 : R) • (LinearMap.id : R →ₗ[R] R))
        (moduleClass 2) =
      DirectSum.of (I.AssociatedGradedModulePiece R) 2
        (I.initialFormModule R 2 ((2 : R) • moduleRep 2)) := by
  let f : R →ₗ[R] R := (2 : R) • LinearMap.id
  exact (I.associatedGradedModuleMapTotal_initialFormModule f 2 (moduleRep 2)).trans
    (congrArg (fun y : ↥(I ^ 2 • (⊤ : Submodule R R)) =>
      DirectSum.of (I.AssociatedGradedModulePiece R) 2 (I.initialFormModule R 2 y))
      (Subtype.ext rfl))

/-- The degree-two piece of the regular module is finite over the quotient by `(X)`. -/
example : Module.Finite (R ⧸ I) (I.AssociatedGradedModulePiece R 2) := by
  have hI : I.FG := by
    change (Submodule.span R ({X} : Set R)).FG
    exact Submodule.fg_span_singleton X
  exact I.associatedGradedModulePiece_finite_of_fg R hI 2

/-- The regular module is finite after taking the total associated graded module. -/
example : Module.Finite G M := inferInstance

end MathlibExtTest.AssociatedGradedModuleRing

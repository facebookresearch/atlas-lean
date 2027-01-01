/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Control.ExponentialPolynomialIntegrability
import Mathlib.Analysis.SpecificLimits.Normed

namespace MathlibExtTest.Analysis.Control.ExponentialPolynomialIntegrability

open MeasureTheory Polynomial MathlibExt.Analysis.Control.ExponentialPolynomialIntegrability

-- No restrictions on the exponent when its coefficient polynomial is zero.
example (a : ℂ) :
    IntegrableOn (fun t : ℝ => ∑ i : Unit,
      (0 : Polynomial ℂ).eval (t : ℂ) * Complex.exp ((fun _ : Unit => a) i * (t : ℂ)))
      (Set.Ici 0) ∧
    Summable (fun n : ℕ => ‖∑ i : Unit,
      (0 : Polynomial ℂ).eval (n : ℂ) * (fun _ : Unit => a) i ^ n‖) := by
  have hinj : Function.Injective (fun _ : Unit => a) := fun _ _ _ => Subsingleton.elim _ _
  have h := exponential_polynomial_integrability_criteria _ (fun _ => 0) hinj.injOn
  exact ⟨h.1.mpr (by simp), h.2.mpr (by simp)⟩

-- A zero base with nonzero constant coefficient contributes at index zero.
example :
    let f (n : ℕ) := ‖∑ i : Unit, (1 : Polynomial ℂ).eval (n : ℂ) * (fun _ : Unit => (0 : ℂ)) i ^ n‖
    Summable f ∧ f 0 = 1 ∧ ∀ n : ℕ, f (n + 1) = 0 := by
  dsimp only
  have hinj : Function.Injective (fun _ : Unit => (0 : ℂ)) := fun _ _ _ => Subsingleton.elim _ _
  exact ⟨(exponential_polynomial_integrability_criteria _ (fun _ => 1) hinj.injOn).2.mpr (by simp),
    by simp, fun n => by simp⟩

private noncomputable def decayingBase : ℂ := (-1 / 2 : ℂ)

-- A nonconstant coefficient does not prevent decay, in either time domain.
example :
    IntegrableOn (fun t : ℝ => (t : ℂ) * Complex.exp (decayingBase * (t : ℂ))) (Set.Ici 0) ∧
      Summable (fun n : ℕ => ‖(n : ℂ) * decayingBase ^ n‖) := by
  have hinj : Function.Injective (fun _ : Unit => decayingBase) :=
    fun _ _ _ => Subsingleton.elim _ _
  have h := exponential_polynomial_integrability_criteria _ (fun _ => X) hinj.injOn
  have hr : decayingBase.re < 0 := by norm_num [decayingBase, Complex.div_re]
  have hn : ‖decayingBase‖ < 1 := by norm_num [decayingBase, norm_div]
  simpa using And.intro (h.1.mpr (fun _ _ => hr)) (h.2.mpr (fun _ _ => hn))

private noncomputable def oscillatoryExponent (i : Bool) : ℂ := if i then Complex.I else 0

-- Both exponents have real part zero; even a nonconstant, oscillatory sum fails.
example :
    ¬ IntegrableOn (fun t : ℝ => ∑ i : Bool,
      (X : Polynomial ℂ).eval (t : ℂ) * Complex.exp (oscillatoryExponent i * (t : ℂ)))
      (Set.Ici 0) := by
  have hinj : Function.Injective oscillatoryExponent := by
    intro i j h
    cases i <;> cases j <;>
      simp_all [oscillatoryExponent, Complex.I_ne_zero, Ne.symm Complex.I_ne_zero]
  intro h
  have hneg := (exponential_polynomial_integrability_criteria _ (fun _ => X) hinj.injOn).1.mp h
    false X_ne_zero
  simp [oscillatoryExponent] at hneg

private noncomputable def alternatingBase (i : Bool) : ℂ := if i then -1 else 1

-- The two opposite unit bases can cancel on odd indices but not yield summability.
example : ¬ Summable (fun n : ℕ => ‖∑ i : Bool,
    (1 : Polynomial ℂ).eval (n : ℂ) * alternatingBase i ^ n‖) := by
  have hinj : Function.Injective alternatingBase := by
    intro i j h
    cases i <;> cases j <;> norm_num [alternatingBase] at *
  intro h
  have hsmall := (exponential_polynomial_integrability_criteria _ (fun _ => 1) hinj.injOn).2.mp h
    false one_ne_zero
  simp [alternatingBase] at hsmall

end MathlibExtTest.Analysis.Control.ExponentialPolynomialIntegrability

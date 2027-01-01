/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Blind contrasts under two coupled odds tilts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Algorithm 2.24, p. 24. Vadhan samples oracle values to estimate a mean. The two-panel odds
restrictions and their sharp count-degree threshold are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.TwoTiltCoinPanelBlindness
open Polynomial

/-- **Cleared contrast of a pair of count panels.** The three rows collect signed
first-panel count weights at zero, one and two second-panel successes, with binomial
multiplicities already absorbed. For independent panels of independent Bernoulli trials with
respective odds $x,y$, the contrast is the displayed numerator divided by the common
positive normalization. Thus the
zero-response experiment can be studied on this numerator itself.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Algorithm 2.24, p. 24. Vadhan uses independent oracle samples for a mean. The paired
count-polynomial contrast at linked odds is defined here. -/
noncomputable def response (P Q R : ℝ[X]) (x y : ℝ) := P.eval x+y*Q.eval x+y^2*R.eval x

/-- **Two linked odds curves have a sharp degree-five blindness threshold.** Let
$P,Q,R$ be the three polynomials of signed count contrasts with $R$ nonzero. The numerator vanishes
at both positive-odds choices $y=x^2$ and $y=x^3$ exactly when its first two rows are
$X^5 R$ and $-(X^2+X^3)R$. Any nonzero invisible contrast therefore needs first-panel
degree at least five, attained by a four-cell example. This is a restriction on two
curves, not a claim of indistinguishability for independently adjustable odds.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Algorithm 2.24, p. 24. Vadhan samples binary oracle outputs independently. The exact
blind contrasts and degree threshold for coupled panel odds are derived here. -/
theorem kernel (P Q R : ℝ[X]) (nz : R ≠ 0) :
    let blind := fun A B D ↦ ∀ x : ℝ,0<x → response A B D x (x^2)=0 ∧ response A B D x (x^3)=0
    (blind P Q R ↔ P=X^5*R ∧ Q= -(X^2+X^3)*R) ∧
      (blind P Q R → 5≤P.natDegree) ∧
      (blind (X^5) (-(X^2+X^3)) 1 ∧ (X^5 : ℝ[X]).natDegree=5) := by
  intro blind
  have iff' (A B D : ℝ[X]) : blind A B D ↔ A=X^5*D ∧ B= -(X^2+X^3)*D := by
    constructor
    · intro h
      have poly (n : ℕ) (v : ∀ x : ℝ,0<x → response A B D x (x^n)=0) :
          A+X^n*B+(X^n)^2*D=0 := by
        apply eq_of_infinite_eval_eq; apply (Set.Ioi_infinite (0:ℝ)).mono
        intro x hx
        simpa only [Set.mem_ofPred_eq,response,eval_add,eval_mul,eval_pow,eval_X,eval_zero]
          using v x hx
      have a := poly 2 (fun x hx ↦ (h x hx).1); have b := poly 3 (fun x hx ↦ (h x hx).2)
      have ne : (X^2-X^3 : ℝ[X])≠0 := by
        intro eq; have e := congrArg (Polynomial.eval (2:ℝ)) eq; norm_num at e
      have sum : B= -(X^2+X^3)*D := by apply mul_left_cancel₀ ne; linear_combination a-b
      exact ⟨by rw [sum] at a; linear_combination a,sum⟩
    · rintro ⟨rfl,rfl⟩ x _; simp only [response,eval_mul,eval_pow,eval_X,eval_neg,eval_add]
      constructor <;> ring
  refine ⟨iff' _ _ _,?_,⟨(iff' ..).mpr (by simp),by simp⟩⟩
  intro h; obtain ⟨p,_⟩ := (iff' ..).mp h
  rw [p,natDegree_mul (pow_ne_zero 5 X_ne_zero) nz]; simp

end MathlibExt.Probability.TwoTiltCoinPanelBlindness

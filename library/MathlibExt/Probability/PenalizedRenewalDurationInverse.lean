/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-!
# One-tick penalties for renewal-duration identification

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.2, zero-error randomized computation, pp. 20–21. Vadhan discusses expected-time zero-error
algorithms. The paired discount experiment and identifiability of both attempt-duration laws are
derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.PenalizedRenewalDurationInverse
open Polynomial

/-- **Discounted duration of a repeated trial with a failure toll.** The successful
and failed one-attempt time subdistributions have generating polynomials $A,B$.
At discount $x$, apply a toll multiplier $v$ for each unsuccessful attempt. For
independent identically distributed attempts and $|v B(x)|<1$, the expected discounted
value is $A(x)/(1-v B(x))$. Elsewhere this is only an algebraic readout when defined.
No toll uses $v=1$ and a one-tick toll uses $v=x$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.2, zero-error randomized computation, pp. 20–21. Vadhan discusses zero-error algorithms and
expected time. The discounted toll experiment for identifying a trial law is defined here. -/
noncomputable def readout {F : Type*} [Field F] (A B : F[X]) (x v : F) := A.eval x/(1-v*B.eval x)

/-- **A one-tick failure toll separates two hidden duration subdistributions.**
Over a field take more distinct discounts than the common degree bound on all four
polynomials. Exclude one, require nonzero reference success transform, and require
nonzero denominators at each discount in both arms of both models. Equality of the two
readings then identifies both polynomials. In contrast, grouping up to two trials into
one replaces the success polynomial by $A(1+B)$ and failure by $B^2$ while preserving
the ordinary transform at nonsingular points. Nonnegative time laws with discounts
strictly between zero and one are the intended probability case.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.2, zero-error randomized computation, pp. 20–21. Vadhan defines zero-error randomized
computation. The two-arm renewal inverse and the ordinary-arm regrouping ambiguity are derived
here. -/
theorem identify {F : Type*} [Field F] (A B C D : F[X]) (S : Finset F) (n : ℕ)
    (deg : A.natDegree ≤ n ∧ B.natDegree ≤ n ∧ C.natDegree ≤ n ∧ D.natDegree ≤ n)
    (many : n < S.card) (valid : ∀ x ∈ S, x ≠ 1 ∧ A.eval x ≠ 0 ∧
      B.eval x ≠ 1 ∧ D.eval x ≠ 1 ∧ x * B.eval x ≠ 1 ∧ x * D.eval x ≠ 1) :
    ((∀ x∈S,readout A B x 1=readout C D x 1 ∧ readout A B x x=readout C D x x) ↔
      A=C ∧ B=D) ∧ ∀ x : F,B.eval x≠1 → (B.eval x)^2≠1 →
        readout A B x 1=readout (A*(1+B)) (B^2) x 1 := by
  constructor
  · constructor
    · intro all; have pt x (hx : x∈S) : A.eval x=C.eval x ∧ B.eval x=D.eval x := by
        obtain ⟨one,nz,b,d,xb,xd⟩ := valid x hx; obtain ⟨p,q⟩ := all x hx
        simp only [readout,one_mul] at p q
        have l := (div_eq_div_iff (sub_ne_zero.mpr b.symm) (sub_ne_zero.mpr d.symm)).mp p
        have r := (div_eq_div_iff (sub_ne_zero.mpr xb.symm) (sub_ne_zero.mpr xd.symm)).mp q
        have eq : A.eval x=C.eval x := by
          apply mul_left_cancel₀ (sub_ne_zero.mpr one.symm); linear_combination r-x*l
        refine ⟨eq,?_⟩; rw [← eq] at l; apply mul_left_cancel₀ nz; linear_combination l
      have lift (P Q : F[X]) (dP : P.natDegree ≤ n) (dQ : Q.natDegree ≤ n)
          (eq : ∀ x∈S,P.eval x=Q.eval x) : P=Q :=
        eq_of_natDegree_lt_card_of_eval_eq _ _ (f := fun i : S ↦ (i:F)) Subtype.val_injective
          (fun i ↦ eq _ i.property) (by simpa using (max_le dP dQ).trans_lt many)
      exact ⟨lift A C deg.1 deg.2.2.1 (fun x hx ↦ (pt x hx).1),
        lift B D deg.2.1 deg.2.2.2 (fun x hx ↦ (pt x hx).2)⟩
    · rintro ⟨rfl,rfl⟩ _ _; exact ⟨rfl,rfl⟩
  · intro x b sq; simp only [readout,eval_mul,eval_pow,eval_add,eval_one,one_mul]
    apply (div_eq_div_iff (sub_ne_zero.mpr b.symm) (sub_ne_zero.mpr sq.symm)).mpr; ring

end MathlibExt.Probability.PenalizedRenewalDurationInverse

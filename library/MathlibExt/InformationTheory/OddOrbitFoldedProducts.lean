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
# Odd-orbit rigidity of folded product measurements

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.2.4, Construction 5.23, folded evaluations, pp. 147–148. Vadhan groups consecutive
multiplicative evaluations. The product-only readout and its orbit-parity obstruction are derived
here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.OddOrbitFoldedProducts
open Polynomial
variable {F : Type*} [Field F]

/-- **Product of two successive multiplicative evaluation symbols.** Multiply the
message values at the given site and its dilate. No separate scale or orientation is
reported; a zero of either evaluation gives a valid zero reading.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.2.4, Construction 5.23, folded evaluations, pp. 147–148. Vadhan forms blocks of consecutive
multiplicative evaluations. The product-only folded reading is defined here. -/
def readout (g x : F) (p : F[X]) := p.eval x*p.eval (g*x)

private noncomputable def dil (s : F) (p : F[X]) := p.comp (C s*X)

private theorem twice (u v : F) (p : F[X]) : dil u (dil v p)=dil (v*u) p := by
  simp only [dil,comp_assoc,mul_comp,C_comp,X_comp,C_mul,mul_assoc]

private theorem chain {R : Type*} [CommRing R] [IsDomain R] (a b : ℕ → R) (nz : ∀ i, a i ≠ 0)
    (step : ∀ i, a i * a (i + 1) = b i * b (i + 1)) (k : ℕ) : a 0*a (2*k+1)=b 0*b (2*k+1) := by
  induction k with
  | zero => exact step 0
  | succ k ih =>
    let i := 2*k+1; change a 0*a i=b 0*b i at ih
    have cross : b i*a (i+2)=a i*b (i+2) := by
      apply mul_left_cancel₀ (nz (i+1)); linear_combination b i*step (i+1)-b (i+2)*step i
    rw [show 2*(k+1)+1=i+2 by dsimp [i]; omega]; apply mul_left_cancel₀ (nz i)
    linear_combination a (i+2)*ih+b 0*cross

/-- **Odd multiplier order makes folded products rigid even beyond the orbit length.**
Let two messages over a field have degree at most $d$ and more than $2d$ distinct
agreement sites for the product readout. A nonzero multiplier with any odd power equal
to one makes equality of the readings equivalent to a single global sign. No individual
site need have a nonzero evaluation, and the odd order can be smaller than the degree.
In characteristic other than two take instead any multiplier $u$ with a positive power
$u^h=-1$, so that its order is even. Then $X^h+1$ and $X^h-1$ are two distinct nonopposite
messages with identical products everywhere (their degree is that exponent $h$).

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.2.4, Construction 5.23, folded evaluations, pp. 147–148. Vadhan uses multiplicatively folded
polynomial words. Odd-cycle product recovery and the obstruction at a negative power are proved
here. -/
theorem rigid (p q : F[X]) (g : F) (ng : g ≠ 0) (k d : ℕ) (odd : g ^ (2 * k + 1) = 1)
    (dp : p.natDegree ≤ d) (dq : q.natDegree ≤ d) (S : Finset F) (many : 2 * d < S.card) :
    ((∀ x∈S,readout g x p=readout g x q) ↔ p=q ∨ p= -q) ∧
      ∀ (u : F) (h : ℕ),0<h → u^h= -1 → (2:F)≠0 → let t : F[X] := X^h
        t+1 ≠ t-1 ∧ t+1 ≠ -(t-1) ∧ ∀ x,readout u x (t+1)=readout u x (t-1) := by
  have nz (r : F[X]) (h : r≠0) n : dil (g^n) r≠0 := by
    intro eq; have e := congrArg (dil ((g^n)⁻¹)) eq
    rw [twice,mul_inv_cancel₀ (pow_ne_zero _ ng)] at e
    apply h; simpa [dil] using e
  constructor
  · constructor
    · intro obs; have deg (r : F[X]) : (r*dil g r).natDegree ≤ 2*r.natDegree := by
        have a := (natDegree_C_mul_le g (X:F[X])); simp at a
        have b : (dil g r).natDegree ≤ r.natDegree := natDegree_comp_le.trans (by nlinarith)
        exact natDegree_mul_le.trans (by omega)
      have eq : p*dil g p=q*dil g q := eq_of_natDegree_lt_card_of_eval_eq _ _
        (f := fun i : S ↦ (i:F)) Subtype.val_injective
        (fun i ↦ by simpa [dil,eval_comp,readout] using obs i i.property)
        (by have a := deg p; have b := deg q; simp only [Fintype.card_coe]; omega)
      have step n : dil (g^n) p*dil (g^(n+1)) p=dil (g^n) q*dil (g^(n+1)) q := by
        have e := congrArg (dil (g^n)) eq
        simpa only [show ∀ a b : F[X],dil (g^n) (a*b)=dil (g^n) a*dil (g^n) b from
          fun _ _ ↦ mul_comp ..,twice,← pow_succ'] using e
      by_cases e : p=0
      · subst p; have zeros : q=0 ∨ dil g q=0 := mul_eq_zero.mp (by simpa using eq.symm)
        rcases zeros with h|h
        · left; exact h.symm
        · by_contra hq; have n : q≠0 := by intro z; exact hq (Or.inl z.symm)
          exact (nz q n 1) (by simpa [dil] using h)
      · have z : p*p=q*q := by simpa [odd,dil] using chain _ _ (nz p e) step k
        have f : (p-q)*(p+q)=0 := by linear_combination z
        exact (mul_eq_zero.mp f).imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left
    · rintro (rfl|e) x _; · rfl
      simp [e,readout]
  · intro u h _ minus two t; have c : (2:F[X])≠0 := by
      intro e; apply two; simpa using congrArg (Polynomial.eval 0) e
    refine ⟨fun e ↦ c (by linear_combination e),fun e ↦ ?_,?_⟩
    · have n : (2:F[X])*t=0 := by linear_combination e
      exact mul_ne_zero c (pow_ne_zero h X_ne_zero) n
    · intro x; simp [t,readout,mul_pow,minus]; ring

end MathlibExt.InformationTheory.OddOrbitFoldedProducts

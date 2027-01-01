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
# Recovery from two reflection-sum readers

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan represents codewords by polynomial evaluations. The
reflected-pair observations and their separation threshold are proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.DoubleReflectionEvaluationRecovery
open Polynomial
variable {F : Type*} [Field F] [CharZero F]

/-- **Sum of the evaluations at a reflected pair of keys.** The two sites add up to
the reader parameter $a$. Neither value is individually observed, and the sum also
applies at a self-paired site.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan evaluates polynomial messages at field elements. The
reflected reader is defined here. -/
def readPair (p : F[X]) (a x : F) := p.eval x+p.eval (a-x)

/-- **Two different reflected-pair readers identify bounded-degree polynomial words.**
Over a characteristic-zero field fix two different reflection parameters. Each reader
uses an arbitrary finite set containing more sites than the common degree bound; the
sets need not coincide. The polynomial is identified if, for each reader, the sums
agree at each labelled site of that reader's own set.
For any single parameter a nonzero linear polynomial is invisible at every field point.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan represents words by evaluating polynomial messages. The
two-reader recovery and the one-reader linear ambiguity are proved here. -/
theorem identify (p q : F[X]) (d : ℕ) (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d)
    (a b : F) (ne : a ≠ b) (S T : Finset F) (hs : d < S.card) (ht : d < T.card) :
    ((∀ x∈S,readPair p a x=readPair q a x) ∧ (∀ x∈T,readPair p b x=readPair q b x) ↔ p=q) ∧
      ∃ w : F[X], w≠0 ∧ w.natDegree=1 ∧ ∀ x,readPair w a x=0 := by
  let R := p-q; have dr : R.natDegree≤d := (natDegree_sub_le ..).trans (max_le hp hq)
  have extend (c : F) (U : Finset F) (big : d<U.card) (fit : ∀ x∈U,readPair p c x=readPair q c x) :
      ∀ x : F, R.eval (c-x)= -R.eval x := by
    let W := R+R.comp (C c-X)
    have lin : (C c-X).natDegree≤1 := (natDegree_sub_le ..).trans (by simp)
    have dw : W.natDegree ≤ d := (natDegree_add_le ..).trans (max_le dr
      (natDegree_comp_le.trans (by nlinarith)))
    have zero : W=0 := eq_of_natDegree_lt_card_of_eval_eq _ _ (f := fun x : U ↦ (x:F))
      Subtype.val_injective (fun x ↦ by
        have e := fit x x.property; dsimp only [readPair] at e
        simp only [W,R,eval_add,eval_comp,eval_sub,eval_C,eval_X,eval_zero]; linear_combination e)
      (by simpa using dw.trans_lt big)
    intro x; have e := congrArg (Polynomial.eval x) zero
    simp only [W,eval_add,eval_comp,eval_sub,eval_C,eval_X,eval_zero] at e; linear_combination e
  constructor
  · constructor
    · rintro ⟨h,k⟩; have A := extend a S hs h; have B := extend b T ht k
      let step := b-a; have sn : step≠0 := sub_ne_zero.mpr ne.symm
      let x₀ := a/2; have start : R.eval x₀=0 := by
        have z := A x₀; rw [show a-x₀=x₀ by dsimp [x₀]; ring] at z; linear_combination z/2
      have zeros (n : ℕ) : R.eval (x₀+n*step)=0 := by
        induction n with
        | zero => simpa using start
        | succ n ih =>
          have z := B (a-(x₀+n*step)); rw [A,ih,neg_zero,neg_zero] at z
          convert z using 2; dsimp [step]; push_cast; ring
      have hR : R=0 := eq_of_natDegree_lt_card_of_eval_eq _ _
        (f := fun i : Fin (d+1) ↦ x₀+(i.val:F)*step) (by
          intro i j eq
          exact Fin.ext (Nat.cast_injective (mul_right_cancel₀ sn (add_left_cancel eq))))
        (fun i ↦ by simpa only [eval_zero] using zeros i.val) (by simp; omega)
      exact sub_eq_zero.mp hR
    · rintro rfl; exact ⟨fun _ _ ↦ rfl,fun _ _ ↦ rfl⟩
  · refine ⟨X-C (a/2),X_sub_C_ne_zero _,natDegree_X_sub_C _,?_⟩
    intro x; simp only [readPair,eval_sub,eval_X,eval_C]; ring

end MathlibExt.InformationTheory.DoubleReflectionEvaluationRecovery

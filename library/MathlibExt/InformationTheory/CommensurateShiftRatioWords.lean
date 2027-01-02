/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Commensurate strides of polynomial ratio words

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan represents messages by evaluations. The ratio comparison
and its multiplicative stride ambiguity are derived here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.CommensurateShiftRatioWords
open Polynomial

/-- **Consecutive stride product of translated evaluations.** Multiply the $m$ translates
of $q$ starting with the unshifted message; the empty product is the unit polynomial.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan uses polynomial evaluations. The consecutive product used
to compare ratio readers is defined here. -/
noncomputable def block (q : ℝ[X]) (h : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | n+1 => block q h n*q.comp (X+C ((n:ℝ)*h))

private noncomputable def sh (t : ℝ) (p : ℝ[X]) := p.comp (X+C t)

private theorem sh_add (x y : ℝ) (p : ℝ[X]) : sh x (sh y p)=sh (x+y) p := by
  simp only [sh,comp_assoc,add_comp,X_comp,C_comp,C_add]; congr 1; ring

/-- **A commensurate clock aliases exactly the consecutive product message.** Let
nonzero real polynomials $p,q$ be read at strides $h,mh$, respectively, with $h\ne0$
and $m\in\mathbb{N}$. Test equality of cross products at more sites than the sum of the
two message degrees. Agreement is equivalent to $p$ being a nonzero constant times
the product of the $m$ consecutive translates of $q$ by multiples of $h$, with the
empty product equal to one when $m=0$.
This uses cross multiplication, so no division at a tested root is assumed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan describes polynomial evaluation codes. The classification
across two ratio clocks is proved here. -/
theorem classify (p q : ℝ[X]) (h : ℝ) (m : ℕ) (hp : p ≠ 0) (hq : q ≠ 0)
    (hh : h ≠ 0) (S : Finset ℝ) (many : p.natDegree + q.natDegree < S.card) :
    (∀ x∈S,p.eval (x+h)*q.eval x=p.eval x*q.eval (x+(m:ℝ)*h)) ↔
      ∃ c : ℝ,c≠0 ∧ p=C c*block q h m := by
  have ss (x t : ℝ) (P : ℝ[X]) : (sh t P).eval x=P.eval (x+t) := by simp [sh,eval_comp]
  have degree (t : ℝ) (P : ℝ[X]) : (sh t P).natDegree=P.natDegree := by simp [sh,natDegree_comp]
  have bn (n : ℕ) : block q h n≠0 := by
    induction n with
    | zero => simp [block]
    | succ n ih => exact mul_ne_zero ih (comp_X_add_C_ne_zero_iff.mpr hq)
  have tel (n : ℕ) : sh h (block q h n)*q=block q h n*sh ((n:ℝ)*h) q := by
    induction n with
    | zero => simp [block,sh]
    | succ n ih =>
      change sh h (block q h n*sh ((n:ℝ)*h) q)*q=_
      rw [show ∀ P Q : ℝ[X],sh h (P*Q)=sh h P*sh h Q from fun a b ↦ mul_comp a b _,sh_add]
      simp only [block,Nat.cast_succ]; rw [show ((n:ℝ)+1)*h=h+n*h by ring]
      change sh h (block q h n)*sh (h+n*h) q*q=block q h n*sh (n*h) q*sh (h+n*h) q
      linear_combination sh (h+n*h) q*ih
  let B := block q h m
  constructor
  · intro obs
    have eq : sh h p*q=p*sh ((m:ℝ)*h) q := by
      apply eq_of_natDegree_lt_card_of_eval_eq _ _ (f := fun x : S ↦ (x:ℝ)) Subtype.val_injective
      · intro i; simpa only [eval_mul,ss] using obs i i.2
      · rw [Fintype.card_coe]; apply lt_of_le_of_lt _ many; apply max_le
        · exact natDegree_mul_le.trans (by rw [degree])
        · exact natDegree_mul_le.trans (by rw [degree])
    have w : sh h p*B=p*sh h B := by
      apply mul_right_cancel₀ hq; dsimp only [B]; linear_combination block q h m*eq-p*tel m
    have long (n : ℕ) : sh (n*h) p*B=p*sh (n*h) B := by
      induction n with
      | zero => simp [sh]
      | succ n ih =>
        have shifted := congrArg (sh h) ih
        change sh h (sh (n*h) p*B)=sh h (p*sh (n*h) B) at shifted
        have prod (a b : ℝ[X]) : sh h (a*b)=sh h a*sh h b := mul_comp a b _
        rw [prod,prod,sh_add,sh_add] at shifted
        simp only [Nat.cast_succ]; rw [show ((n:ℝ)+1)*h=h+n*h by ring]
        apply mul_right_cancel₀ (show sh h B≠0 from comp_X_add_C_ne_zero_iff.mpr (bn m))
        linear_combination B*shifted+sh (h+n*h) B*w
    obtain ⟨z,nz⟩ : ∃ z : ℝ,B.eval z≠0 := by
      by_contra! bad; exact bn m (Polynomial.funext (fun u ↦ by simpa only [eval_zero] using bad u))
    let c := p.eval z/B.eval z
    have equal : p=C c*B := by
      apply eq_of_infinite_eval_eq
      apply (Set.infinite_range_of_injective (f := fun n : ℕ ↦ z+n*h) ?_).mono
      · rintro _ ⟨n,rfl⟩; have e := congrArg (Polynomial.eval z) (long n)
        simp only [eval_mul,ss] at e; simp only [Set.mem_ofPred_eq,eval_mul,eval_C,c]
        field_simp [nz]; linear_combination e
      · intro i j e; have e' : (i:ℝ)=(j:ℝ) := mul_right_cancel₀ hh (add_left_cancel e)
        exact_mod_cast e'
    exact ⟨c,fun z ↦ hp (by simpa [z] using equal),equal⟩
  · rintro ⟨c,_,eq⟩ x _; have e := congrArg (Polynomial.eval x) (tel m)
    simp only [eval_mul,ss] at e; rw [eq]; simp only [eval_mul,eval_C]; linear_combination c*e

end MathlibExt.InformationTheory.CommensurateShiftRatioWords

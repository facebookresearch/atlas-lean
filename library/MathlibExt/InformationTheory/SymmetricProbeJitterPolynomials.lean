/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-!
# Unoriented input jitter of polynomial probes

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14 and Proposition 5.15, pp. 139–140. Vadhan uses finite-field polynomial
evaluations. Identification of a common characteristic-zero message and its two opposite probe
shifts is proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.SymmetricProbeJitterPolynomials
open Polynomial Finset
variable {F : Type*} [Field F] [CharZero F]

/-- **Unordered agreement of a pair of jittered polynomial probes.** Each comparison
uses the two opposite displacements from the named site. Its orientation can be different
at every site; coincident values and zero displacements are allowed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14 and Proposition 5.15, pp. 139–140. Vadhan evaluates polynomials to encode
messages. This unmarked two-probe experiment is defined here. -/
def agrees (p q : F[X]) (h k x : F) :=
  (p.eval (x+h)=q.eval (x+k) ∧ p.eval (x-h)=q.eval (x-k)) ∨
    (p.eval (x+h)=q.eval (x-k) ∧ p.eval (x-h)=q.eval (x+k))

private theorem periodOnly (p : F[X]) (deg : 0 < p.natDegree) (h k : F)
    (same : taylor h p = taylor k p) : h=k := by
  by_contra ne
  have eq := congrArg (taylor (-k)) same
  simp only [taylor_taylor,neg_add_cancel,taylor_zero] at eq
  let a := -k+h; have nz : a≠0 := by dsimp [a]; intro z; apply ne; linear_combination z
  have orbit (n : ℕ) : p.eval (n*a)=p.eval 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have t := congrArg (Polynomial.eval ((n:F)*a)) eq
      rw [taylor_eval] at t; rw [Nat.cast_succ,add_mul,one_mul]; exact t.trans ih
  have inj : Function.Injective (fun n : ℕ ↦ (n:F)*a) := fun _ _ e ↦
    Nat.cast_injective (mul_right_cancel₀ nz e)
  have const : p=C (p.eval 0) := by
    apply eq_of_infinite_eval_eq; apply (Set.infinite_range_of_injective inj).mono
    rintro _ ⟨n,rfl⟩; change p.eval ((n:F)*a)=(C (p.eval 0)).eval _; simpa using orbit n
  rw [const,natDegree_C] at deg; omega

/-- **Local orientation loss leaves only the global sign of a symmetric displacement.**
Let a nonconstant reference and a comparison polynomial over a characteristic-zero field
have degree at most $d$. On more than $2d$ distinct named sites, unordered agreement of
both shifted evaluations is equivalent to equality of the messages and equality of the
two displacements up to one simultaneous sign. A constant message, in contrast, has the
same probe pair at every displacement.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14 and Proposition 5.15, pp. 139–140. Vadhan uses degree bounds to compare
evaluation words. The unknown displacement and the joint message calibration here are proved in
characteristic zero. -/
theorem identify (p q : F[X]) (h k : F) (d : ℕ) (dp : p.natDegree ≤ d) (dq : q.natDegree ≤ d)
    (nonconst : 0 < p.natDegree) (S : Finset F) (many : 2 * d < S.card) :
    (∀ x∈S,agrees p q h k x) ↔ p=q ∧ (h=k ∨ h= -k) := by
  classical
  let A := taylor h p; let B := taylor (-h) p; let U := taylor k q; let V := taylor (-k) q
  have polyEq (f : F[X]) (small : f.natDegree ≤ 2*d) (z : ∀ x∈S,f.eval x=0) : f=0 :=
    eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (f := fun x : S ↦ (x:F)) Subtype.val_injective
      (fun x ↦ z _ x.property) (by simpa using small.trans_lt many)
  constructor
  · intro all
    have da : A.natDegree ≤ d := (natDegree_taylor ..).trans_le dp
    have db : B.natDegree ≤ d := (natDegree_taylor ..).trans_le dp
    have du : U.natDegree ≤ d := (natDegree_taylor ..).trans_le dq
    have dv : V.natDegree ≤ d := (natDegree_taylor ..).trans_le dq
    have fit x (hx : x∈S) : (A.eval x=U.eval x ∧ B.eval x=V.eval x) ∨
        (A.eval x=V.eval x ∧ B.eval x=U.eval x) := by
      simpa [agrees,A,B,U,V,taylor_eval,sub_eq_add_neg] using all x hx
    have zero : (A-U)*(A-V)=0 := by
      apply polyEq _ (Polynomial.natDegree_mul_le.trans (by
        have i := (natDegree_sub_le A U).trans (max_le da du)
        have j := (natDegree_sub_le A V).trans (max_le da dv); omega))
      intro x hx; rcases fit x hx with f|f <;> simp [eval_mul,eval_sub,f.1]
    have sums : A+B=U+V := by
      apply sub_eq_zero.mp; apply polyEq _ ((natDegree_sub_le ..).trans (by
        have i := (natDegree_add_le A B).trans (max_le da db)
        have j := (natDegree_add_le U V).trans (max_le du dv); omega))
      intro x hx; rcases fit x hx with f|f <;> simp [eval_sub,eval_add,f.1,f.2,add_comm]
    have same (s : F) (e : taylor h p=taylor s q) (f : taylor (-h) p=taylor (-s) q) :
        p=q ∧ h=s := by
      have l := congrArg (taylor (-s)) e; have r := congrArg (taylor s) f
      simp only [taylor_taylor,neg_add_cancel,add_neg_cancel,taylor_zero] at l r
      have eq := periodOnly p nonconst _ _ (l.trans r.symm)
      have hs : h=s := by apply mul_left_cancel₀ (show (2:F)≠0 by norm_num); linear_combination eq
      subst s; exact ⟨by simpa using l,rfl⟩
    rcases mul_eq_zero.mp zero with e|e
    · have h₁ := sub_eq_zero.mp e; have h₂ : B=V := by rw [h₁] at sums; exact add_left_cancel sums
      obtain ⟨a,b⟩ := same k h₁ h₂; exact ⟨a,Or.inl b⟩
    · have h₁ := sub_eq_zero.mp e; have h₂ : B=U := by
        rw [h₁,add_comm U V] at sums; exact add_left_cancel sums
      obtain ⟨a,b⟩ := same (-k) h₁ (by simpa using h₂); exact ⟨a,Or.inr b⟩
  · rintro ⟨rfl,e|e⟩ x _
    · rw [e]; exact Or.inl ⟨rfl,rfl⟩
    · rw [e]; exact Or.inr ⟨by simp [sub_eq_add_neg],by simp⟩

end MathlibExt.InformationTheory.SymmetricProbeJitterPolynomials

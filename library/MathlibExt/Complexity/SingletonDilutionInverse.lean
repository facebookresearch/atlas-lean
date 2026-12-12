/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Polynomial Finset

/-- **Single- and double-batch singleton readings identify a count law and detector.**
Conditional on the counts, miss each item independently with probability $x$, also across
the two iid batches. The chance of one survivor from a bounded count with PGF $P$ is
$(1-x)P'(x)$. Pooling two independent batches multiplies this chance by $2P(x)$.
A shared detector applies an unknown floor and positive gain. For competing nonconstant
normalized PGFs of degrees at most $N$, readings at more than $2N$ distinct probe values
identify both detector levels and all count masses. The zero-count coefficient need not
vanish. In fact the polynomial criterion needs no coefficient sign assumptions.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.24, p. 237, specifies independent binary coordinates with
individual biases. Simultaneous recovery of a finite positive-degree count PGF and unknown
singleton reporting levels is proved here. -/
theorem singleton_dilution_inverse (N : ℕ) (P Q : ℝ[X]) (f g u v : ℝ)
    (hg : 0 < g)
    (np : 0 < P.natDegree) (dp : P.natDegree ≤ N) (dq : Q.natDegree ≤ N)
    (S : Finset ℝ) (many : 2 * N < S.card) :
    let A := fun (a b : ℝ) (F : ℝ[X]) => C a+C b*((1-X)*F.derivative)
    let B := fun (a b : ℝ) (F : ℝ[X]) => C a+C (2*b)*((1-X)*F.derivative*F)
    ((∀ x∈S,(A f g P).eval x=(A u v Q).eval x) ∧
      (∀ x∈S,(B f g P).eval x=(B u v Q).eval x)) ↔ f=u ∧ g=v ∧ P=Q := by
  classical
  intro A B; refine ⟨fun ⟨a,b⟩ => ?_,by rintro ⟨rfl,rfl,rfl⟩; simp⟩
  have dX : ((1:ℝ[X])-X).natDegree≤1 := (natDegree_sub_le ..).trans (by simp)
  have derivBound (F : ℝ[X]) (df : F.natDegree≤N) : ((1-X)*F.derivative).natDegree≤N := by
    have nd := natDegree_derivative (p := F); apply (natDegree_mul_le_of_le dX le_rfl).trans
    omega
  have bA a b (F : ℝ[X]) (d : F.natDegree≤N) : (A a b F).natDegree≤2*N := by
    apply (natDegree_add_le ..).trans; apply max_le; · simp
    exact ((natDegree_C_mul_le ..).trans (derivBound F d)).trans (by omega)
  have bB a b (F : ℝ[X]) (d : F.natDegree≤N) : (B a b F).natDegree≤2*N := by
    apply (natDegree_add_le ..).trans; apply max_le; · simp
    exact (natDegree_C_mul_le ..).trans
      ((natDegree_mul_le_of_le (derivBound F d) d).trans (by omega))
  have ident (U V : ℝ[X]) (du : U.natDegree≤2*N) (dv : V.natDegree≤2*N)
      (eq : ∀ x∈S,U.eval x=V.eval x) : U=V := by
    apply sub_eq_zero.mp; apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ S
    · intro x hx; rw [eval_sub,eq x hx,sub_self]
    · exact ((natDegree_sub_le ..).trans (max_le du dv)).trans_lt many
  have first := ident _ _ (bA f g P dp) (bA u v Q dq) a
  have second := ident _ _ (bB f g P dp) (bB u v Q dq) b
  have eq : f=u := by simpa [A] using congrArg (Polynomial.eval 1) first
  subst u
  let D := fun (b : ℝ) (F : ℝ[X]) => C b*((1-X)*F.derivative)
  have common : D g P=D v Q := add_left_cancel first
  have prod : D g P*P=D v Q*Q := by
    have vs := add_left_cancel second; change C (2*g)*_=C (2*v)*_ at vs
    simp only [C_mul,C_ofNat] at vs; apply mul_left_cancel₀ (show (2:ℝ[X])≠0 by norm_num)
    dsimp only [D]; linear_combination vs
  have nx : (1-X:ℝ[X])≠0 := by
    intro h; have z := congrArg (Polynomial.eval (0:ℝ)) h; norm_num at z
  have deriv : P.derivative≠0 := by
    intro h; have eq := eq_C_of_derivative_eq_zero h
    have z := congrArg natDegree eq; simp at z; omega
  have nd : D g P≠0 := mul_ne_zero (C_ne_zero.mpr hg.ne') (mul_ne_zero nx deriv)
  have same : P=Q := mul_left_cancel₀ nd (by rwa [←common] at prod)
  subst Q; have gain := mul_right_cancel₀ (mul_ne_zero nx deriv) common
  exact ⟨rfl,C_injective gain,rfl⟩

end MathlibExt.Probability

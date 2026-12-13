/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-! # Two hidden geometric backoff modes and an unknown retry stage -/

@[expose] public section
namespace BackoffMix
open Polynomial

/-- **The retry clock multiplies the failure-stage transform by a mixed geometric wait.**
The polynomial records the masses of failures at their stage times. For each
candidate take 0<r<s<1 and 0<p<1. Conditional on any failure stage, choose retention
r with probability p and s otherwise; given the stage and chosen retention t, the
added delay k≥0 has probability (1−t)tᵏ. For a discount 0<z<1, read the expectation of
z^(stage+delay) on failures, zero on success, without seeing which stage or mode produced it.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text gives randomized computations.
The observed retry transform is local. Defined here. -/
def reading (F : ℚ[X]) (r s p z : ℚ) := F.eval z*(p*(1-r)/(1-r*z)+(1-p)*(1-s)/(1-s*z))

/-- **Positive stage masses separate from two hidden backoff modes at finitely many discounts.**
For each candidate take 0<r<s<1 and 0<p<1. Conditional on any failure stage, choose
retention r with probability p and s otherwise; given the stage and chosen retention
t, the added delay k≥0 has probability (1−t)tᵏ. Read the expectation of
z^(stage+delay) on failures, zero on success. Use any distinct discounts strictly
between zero and one, with more than three plus the maximum failure-stage degree.
Each candidate failure polynomial is positive at every positive argument, as holds
for nonzero nonnegative masses. Equal retry readings then fix both ordered retention
rates, their mixing weight and every stage mass. No clock realization, individual
failure time, or backoff mode is observed.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives random computation.
The finite separation theorem is local. Proved here. -/
theorem recover (F G : ℚ[X]) (r s p R S P : ℚ) (a : 0 < r ∧ r < s ∧ s < 1 ∧ 0 < p ∧ p < 1)
    (b : 0 < R ∧ R < S ∧ S < 1 ∧ 0 < P ∧ P < 1) (positive : ∀ z > 0, 0 < F.eval z ∧ 0 < G.eval z)
    {I : Type*} [Fintype I] (z : I → ℚ) (keys : Function.Injective z)
    (inside : ∀ i, 0 < z i ∧ z i < 1)
    (many : max F.natDegree G.natDegree + 3 < Fintype.card I)
    (same : ∀ i, reading F r s p (z i) = reading G R S P (z i)) :
    r = R ∧ s = S ∧ p = P ∧ F = G := by
  obtain ⟨rp,rs,st,pp,pt⟩:=a; obtain ⟨Rp,RS,St,Pp,Pt⟩:=b
  let L := fun t : ℚ => 1-C t*X
  let N := fun t u h : ℚ => C (h*(1-t))*L u + C ((1-h)*(1-u))*L t
  have ell t x : (L t).eval x=1-t*x := by simp [L]
  have degree t : (L t).natDegree≤1 := by dsimp [L]; compute_degree
  have degN t u h : (N t u h).natDegree≤1 := le_trans (natDegree_add_le ..)
    (max_le ((natDegree_C_mul_le ..).trans (degree u)) ((natDegree_C_mul_le ..).trans (degree t)))
  have prod (W : ℚ[X]) t u h v w : (W*N t u h*L v*L w).natDegree≤W.natDegree+3 := by
    have h₁:=natDegree_mul_le (p:=W) (q:=N t u h); have h₂:=natDegree_mul_le (p:=W*N t u h) (q:=L v)
    have h₃:=natDegree_mul_le (p:=W*N t u h*L v) (q:=L w)
    have :=degN t u h; have :=degree v; have :=degree w; omega
  have non (t x : ℚ) (tp : 0<t) (tt : t<1) (xp : 0<x) (xt : x<1) : 1-t*x≠0 := by
    nlinarith [mul_pos tp (sub_pos.mpr xt)]
  have poly : F*N r s p*L R*L S=G*N R S P*L r*L s := by
    apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ keys _ (by
      have :=prod F r s p R S; have :=prod G R S P r s; omega)
    intro i; let x:=z i; have eq:=same i; have h:=inside i
    have clear (t u h : ℚ) (nt : 1-t*x≠0) (nu : 1-u*x≠0) (W : ℚ[X]) :
        reading W t u h x*((1-t*x)*(1-u*x))=W.eval x*(N t u h).eval x := by
      simp only [reading,N,eval_add,eval_mul,eval_C,ell]
      generalize hd : 1-t*x=d at nt ⊢; generalize he : 1-u*x=e at nu ⊢
      field_simp [nt,nu]
    have l:=clear r s p (non _ _ rp (rs.trans st) h.1 h.2) (non _ _ (rp.trans rs) st h.1 h.2) F
    have k:=clear R S P (non _ _ Rp (RS.trans St) h.1 h.2) (non _ _ (Rp.trans RS) St h.1 h.2) G
    change reading F r s p x=reading G R S P x at eq
    change (F*N r s p*L R*L S).eval x=(G*N R S P*L r*L s).eval x
    simp only [eval_mul,ell]; rw [←l,←k,eq]; ring
  have at' x := congrArg (Polynomial.eval x) poly
  have pole (t u h : ℚ) (tp : 0<t) (tt : t<1) (ht : 0<h) (tu : t≠u) : (N t u h).eval (1/t)≠0 := by
    simp only [N,eval_add,eval_mul,eval_C,ell]; rw [show t*(1/t)=1 by field_simp]
    rw [sub_self,mul_zero,add_zero]; apply mul_ne_zero (mul_ne_zero ht.ne' (sub_pos.mpr tt).ne')
    intro zero; apply tu; field_simp [tp.ne'] at zero; linarith
  have roots t (tp : 0<t) (zero : (L r).eval (1/t)=0 ∨ (L s).eval (1/t)=0)
      (good : (N r s p).eval (1/t)≠0) : t=R ∨ t=S := by
    have eq := at' (1/t); simp only [eval_mul] at eq
    rcases zero with z|z <;> rw [z] at eq <;> simp only [mul_zero,zero_mul] at eq
    all_goals have f:= (positive (1/t) (by positivity)).1.ne'
              rcases mul_eq_zero.mp eq with v|v
              · rcases mul_eq_zero.mp v with w|w; · exact False.elim ((mul_ne_zero f good) w)
                left; rw [ell] at w; field_simp [tp.ne'] at w; linarith
              · right; rw [ell] at v; field_simp [tp.ne'] at v; linarith
  have rr := roots r rp (Or.inl (by rw [ell]; field_simp [rp.ne']; ring))
    (pole r s p rp (rs.trans st) pp rs.ne)
  have ss := roots s (rp.trans rs) (Or.inr (by rw [ell]; field_simp [(rp.trans rs).ne']; ring)) (by
    have eq : N r s p=N s r (1-p) := by simp [N,add_comm]
    rw [eq]; exact pole s r (1-p) (rp.trans rs) st (sub_pos.mpr pt) rs.ne.symm)
  obtain ⟨rfl,rfl⟩ : r=R ∧ s=S := by rcases rr with e|e <;> rcases ss with f|f <;> grind
  have nz t : L t≠0 := by intro eq; have z:=congrArg (Polynomial.eval 0) eq; simp [ell] at z
  have cancel := mul_right_cancel₀ (nz _) (mul_right_cancel₀ (nz _) poly)
  let a:=p*(1-r)+(1-p)*(1-s); let b:=p*(1-r)*s+(1-p)*(1-s)*r
  have bp : 0<b := add_pos (mul_pos (mul_pos pp (sub_pos.mpr (rs.trans st))) (rp.trans rs))
    (mul_pos (mul_pos (sub_pos.mpr pt) (sub_pos.mpr st)) rp)
  have ap : 0<a := add_pos (mul_pos pp (sub_pos.mpr (rs.trans st)))
    (mul_pos (sub_pos.mpr pt) (sub_pos.mpr st))
  have key : (N r s p).eval (a/b)=0 := by simp [N,ell]; field_simp [bp.ne']; dsimp [a,b]; ring
  have eq:=congrArg (Polynomial.eval (a/b)) cancel; simp only [eval_mul,key,mul_zero] at eq
  have root := (mul_eq_zero.mp eq.symm).resolve_left (positive _ (div_pos ap bp)).2.ne'
  simp [N,ell] at root; field_simp [bp.ne'] at root; dsimp [a,b] at root
  have split : (P-p)*((1-r)*(1-s)*(s-r))=0 := by linear_combination -root
  have pe:=sub_eq_zero.mp ((mul_eq_zero.mp split).resolve_right
    (mul_pos (mul_pos (sub_pos.mpr (rs.trans st)) (sub_pos.mpr st)) (sub_pos.mpr rs)).ne')
  subst P; have num : N r s p≠0 := by intro zero; have u:=congrArg (Polynomial.eval 0) zero
                                      simp [N,ell] at u; dsimp [a] at ap; linarith
  exact ⟨rfl,rfl,rfl,mul_right_cancel₀ num cancel⟩

/-- **Positivity only on the measured unit interval does not suffice for separation.**
Two different affine stage polynomials are positive there and normalized to one
at unit discount. With the same ordered rates and different mixture weights
they give identical retry readings at every interior discount. Their negative
linear coefficients exclude them from genuine failure-stage distributions.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source provides random computation.
The signed-stage obstruction is local. Proved here. -/
theorem signed : ∃ F G : ℚ[X], F ≠ G ∧ F.eval 1 = 1 ∧ G.eval 1 = 1 ∧
    ∀ z : ℚ, 0 < z → z < 1 → 0 < F.eval z ∧ 0 < G.eval z ∧
      reading F (1/4) (1/2) (1/3) z = reading G (1/4) (1/2) (2/3) z := by
  let F : ℚ[X]:=C (16/9)-C (7/9)*X; let G : ℚ[X]:=C (14/9)-C (5/9)*X
  refine ⟨F,G,?_,by norm_num [F],by norm_num [G],?_⟩
  · intro eq; have key:=congrArg (Polynomial.eval 0) eq; norm_num [F,G] at key
  · intro z low high; simp only [F,G,reading,eval_sub,eval_C,eval_mul,eval_X]
    refine ⟨by linarith,by linarith,?_⟩
    have a : 1-(1/4:ℚ)*z≠0 := by linarith
    have b : 1-(1/2:ℚ)*z≠0 := by linarith
    field_simp; ring_nf at *; grind

end BackoffMix

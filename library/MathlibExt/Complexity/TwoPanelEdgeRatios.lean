/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Polynomial

/-- **Three unindexed edge ratios identify two Bernoulli odds and their common trial count.**
Sum two independent binomial panels of equal positive length, each with success
probability strictly between zero and one. The measurements are the
first-to-zero count ratio, the second-to-zero ratio, and the corresponding first inward
ratio at the upper edge. The actual index of the upper edge is not reported. These
three numbers determine the common length and the two success odds up to exchange.
The recurrence below multiplies the normalized generating polynomial by one pair of
linear factors, retaining its first three coefficients; upper-edge expansion uses the
reciprocal odds.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.24, p. 237, considers independent bits whose coordinate
biases can differ. Identification of a common unreported length and two odds classes from the
two ends of a count histogram is proved here. -/
theorem two_panel_edge_ratios (n N : ℕ) (pn : 0 < n) (pN : 0 < N) (a b A B : ℝ)
    (pa : 0 < a) (pb : 0 < b) (pA : 0 < A) (pB : 0 < B) :
    let edge := fun (a b : ℝ) (k : ℕ) => Nat.rec (motive := fun _ => ℝ × ℝ) (0,0)
      (fun _ z => (z.1+(a+b),z.2+z.1*(a+b)+a*b)) k
    let read := fun a b k => ((edge a b k).1,(edge (1/a) (1/b) k).1,(edge a b k).2)
    (∀ (u v : ℝ) (k : ℕ),∃ H : ℝ[X],((1+C u*X)*(1+C v*X))^k=
      1+C (edge u v k).1*X+C (edge u v k).2*X^2+X^3*H) ∧
      (read a b n=read A B N ↔ n=N ∧ ((a=A ∧ b=B) ∨ (a=B ∧ b=A))) := by
  intro edge read
  have pair (u v : ℝ) (k : ℕ) : edge u v k=
      ((k:ℝ)*(u+v),(k:ℝ)*((k:ℝ)-1)/2*(u+v)^2+k*(u*v)) := by
    induction k with
    | zero => simp [edge]
    | succ k ih =>
      change ((edge u v k).1+(u+v),(edge u v k).2+(edge u v k).1*(u+v)+u*v)=_
      rw [ih]; push_cast; congr 1 <;> ring
  refine ⟨?_,?_⟩
  · intro u v k; induction k with
    | zero => exact ⟨0,by simp [edge]⟩
    | succ k ih =>
      obtain ⟨H,eq⟩ := ih; let b := edge u v k
      refine ⟨H*((1+C u*X)*(1+C v*X))+C (b.1*(u*v)+b.2*(u+v))+C (b.2*(u*v))*X,?_⟩
      rw [pow_succ,eq]; change (1+C b.1*X+C b.2*X^2+X^3*H)*_=
        1+C (b.1+(u+v))*X+C (b.2+b.1*(u+v)+u*v)*X^2+X^3*_
      simp only [map_add,map_mul]; ring
  constructor
  · intro eq; have f := congrArg Prod.fst eq
    have g := congrArg (fun z : ℝ × ℝ × ℝ => z.2.1) eq
    have h := congrArg (fun z : ℝ × ℝ × ℝ => z.2.2) eq
    simp only [read,pair] at f g h
    let l := (n:ℝ)*(a+b); let r := (n:ℝ)*(1/a+1/b)
    have pos : 0<(n:ℝ) := by exact_mod_cast pn
    have pos' : 0<(N:ℝ) := by exact_mod_cast pN
    have pl : 0<l := mul_pos pos (add_pos pa pb)
    have pr : 0<r := mul_pos pos (add_pos (one_div_pos.mpr pa) (one_div_pos.mpr pb))
    have standard (k u v : ℝ) (pk : 0<k) (pu : 0<u) (pv : 0<v)
        (e : l=k*(u+v)) (z : r=k*(1/u+1/v)) :
        k*(k-1)/2*(u+v)^2+k*(u*v)=l^2/2-l^2/(2*k)+k*l/r := by
      rw [e,z]; field_simp [pk.ne',pu.ne',pv.ne',(add_pos pu pv).ne']; ring
    rw [standard _ _ _ pos pa pb rfl rfl,standard _ _ _ pos' pA pB f g] at h
    have mono (x y : ℝ) (px : 0<x) (lt : x<y) :
        l^2/2-l^2/(2*x)+x*l/r<l^2/2-l^2/(2*y)+y*l/r := by
      have v := div_lt_div_of_pos_left (sq_pos_of_pos pl) (mul_pos two_pos px)
        (by linarith only [lt] : 2*x<2*y)
      have w := div_lt_div_of_pos_right (mul_lt_mul_of_pos_right lt pl) pr
      linarith only [v,w]
    have same : (n:ℝ)=N := by
      rcases lt_trichotomy (n:ℝ) N with lt|lt|lt
      · exact False.elim ((mono _ _ pos lt).ne h)
      · exact lt
      · exact False.elim ((mono _ _ pos' lt).ne h.symm)
    have nn : n=N := by exact_mod_cast same
    subst N; have sum := mul_left_cancel₀ pos.ne' f; have inv := mul_left_cancel₀ pos.ne' g
    have mul : a*b=A*B := by
      field_simp [pa.ne',pb.ne',pA.ne',pB.ne'] at inv
      apply mul_right_cancel₀ (add_pos pa pb).ne'; linear_combination -inv+a*b*sum
    have fact : (a-A)*(a-B)=0 := by linear_combination a*sum-mul
    refine ⟨rfl,?_⟩; rcases mul_eq_zero.mp fact with e|e
    · left; constructor <;> linarith only [e,sum]
    · right; constructor <;> linarith only [e,sum]
  · rintro ⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩; · rfl
    dsimp only [read]; simp only [pair,add_comm a b,add_comm (1/a) (1/b),mul_comm a b]

end MathlibExt.Probability

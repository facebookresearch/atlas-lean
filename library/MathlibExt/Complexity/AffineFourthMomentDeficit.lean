/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Finset

private def avg {n : ℕ} {Ω : Type*} [Fintype Ω] (p : Fin n → Ω → ℝ)
    (f : (Fin n → Ω) → ℝ) : ℝ := ∑ x, (∏ i,p i (x i))*f x

private lemma split {n : ℕ} {Ω : Type*} [Fintype Ω] (p : Fin (n + 1) → Ω → ℝ)
    (f : (Fin (n + 1) → Ω) → ℝ) : avg p f = ∑ z,p 0 z * avg (fun i => p i.succ)
      (fun y => f (Fin.cons z y)) := by
  classical
  dsimp only [avg]; rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Ω)).sum_comp,
    Fintype.sum_prod_type]; simp only [Fin.consEquiv,Equiv.coe_fn_mk,Fin.prod_univ_succ,
    Fin.cons_zero,Fin.cons_succ,mul_assoc,mul_sum]

private lemma recurrence {Ω : Type*} [Fintype Ω] (n : ℕ) (p X : Fin n → Ω → ℝ)
    (norm : ∀ i, ∑ z, p i z = 1) (h1 : ∀ i, ∑ z, p i z * X i z = 0)
    (h3 : ∀ i, ∑ z, p i z * (X i z) ^ 3 = 0) (c : ℝ) :
    let V := ∑ i,∑ z,p i z*(X i z)^2
    let D := ∑ i,(3*(∑ z,p i z*(X i z)^2)^2-∑ z,p i z*(X i z)^4)
    let L := fun x : Fin n → Ω => c+∑ i,X i (x i)
    avg p (fun x => (L x)^2) = c^2+V ∧ avg p (fun x => (L x)^4) =
      3*(c^2+V)^2-2*c^4-D := by
  induction n generalizing c with
  | zero => simp [avg]; ring
  | succ n ih =>
    let Y i := X (Fin.succ i); let q i := p (Fin.succ i)
    let V := ∑ i,∑ z,q i z*(Y i z)^2
    let D := ∑ i,(3*(∑ z,q i z*(Y i z)^2)^2-∑ z,q i z*(Y i z)^4)
    let A := ∑ z,p 0 z*(X 0 z)^2; let B := ∑ z,p 0 z*(X 0 z)^4
    let L (b : ℝ) (y : Fin n → Ω) := b+∑ i,Y i (y i)
    have h (b : ℝ) := ih q Y (fun i => norm i.succ) (fun i => h1 i.succ) (fun i => h3 i.succ) b
    change ∀ b, avg q (fun x => (L b x)^2)=b^2+V ∧
      avg q (fun x => (L b x)^4)=3*(b^2+V)^2-2*b^4-D at h
    dsimp only; rw [split,split,Fin.sum_univ_succ (fun i => ∑ z,p i z*(X i z)^2),
      Fin.sum_univ_succ (fun i => 3*(∑ z,p i z*(X i z)^2)^2-∑ z,p i z*(X i z)^4)]
    have l z y : c+∑ i,X i (Fin.cons z y i)=L (c+X 0 z) y := by
      rw [Fin.sum_univ_succ]; simp [L,Y,add_assoc]
    simp_rw [l]; change (∑ z,p 0 z*avg q (fun y => (L (c+X 0 z) y)^2))=c^2+(A+V) ∧
      (∑ z,p 0 z*avg q (fun y => (L (c+X 0 z) y)^4))=_
    simp_rw [fun b => (h b).1,fun b => (h b).2]
    have two z : p 0 z*((c+X 0 z)^2+V) =
        (c^2+V)*p 0 z+(2*c)*(p 0 z*X 0 z)+p 0 z*(X 0 z)^2 := by ring
    have four z : p 0 z*(3*((c+X 0 z)^2+V)^2-2*(c+X 0 z)^4-D) =
        (c^4+6*c^2*V+3*V^2-D)*p 0 z + (4*c^3+12*c*V)*(p 0 z*X 0 z) +
        (6*c^2+6*V)*(p 0 z*(X 0 z)^2)+(4*c)*(p 0 z*(X 0 z)^3)+p 0 z*(X 0 z)^4 := by ring
    simp_rw [two,four,sum_add_distrib,← mul_sum,norm,h1,h3,mul_one,mul_zero,add_zero]
    change _=c^2+(A+V) ∧ _=3*(c^2+(A+V))^2-2*c^4-(3*A^2-B+D)
    dsimp only [A,B]; constructor <;> ring

/-- **The affine fourth-moment deficit splits into the individual deficits and an offset.**
Take independent finite-valued summands with zero first and third raw moments. Write $v_i$
and $m_i$ for their second and fourth moments and assume $m_i\le3v_i^2$. For their sum
plus a constant $c$, three times the squared second moment minus the fourth moment equals
$2c^4+\sum_i(3v_i^2-m_i)$. It vanishes exactly when $c=0$ and every single-coordinate
bound is an equality. Weights may already be absorbed into the summands. The formula
also holds for signed, normalized product weights satisfying the same moment conditions.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 9.2, p. 270, which asks for the factor-three fourth moment
bound for affine forms of independent centered inputs with vanishing third moments and fourth
moments at most three times their squared second moments. The exact deficit identity, equality
cases and extension to normalized finite product weights without a sign restriction are proved
here. -/
theorem affine_fourth_moment_deficit {Ω : Type*} [Fintype Ω] {n : ℕ}
    (p X : Fin n → Ω → ℝ) (norm : ∀ i, ∑ z, p i z = 1) (h1 : ∀ i, ∑ z, p i z * X i z = 0)
    (h3 : ∀ i, ∑ z, p i z * (X i z) ^ 3 = 0) (c : ℝ) :
    let v := fun i => ∑ z,p i z*(X i z)^2
    let m := fun i => ∑ z,p i z*(X i z)^4
    let L := fun x : Fin n → Ω => c+∑ i,X i (x i)
    let E := fun f : (Fin n → Ω) → ℝ => ∑ x,(∏ i,p i (x i))*f x
    3*(E (fun x => L x^2))^2-E (fun x => L x^4)=2*c^4+∑ i,(3*(v i)^2-m i) ∧
      ((∀ i,m i≤3*(v i)^2) → E (fun x => L x^4) ≤ 3*(E (fun x => L x^2))^2 ∧
        (E (fun x => L x^4) = 3*(E (fun x => L x^2))^2 ↔ c=0 ∧ ∀ i,m i=3*(v i)^2)) := by
  intro v m L E
  have h := recurrence n p X norm h1 h3 c
  change E (fun x => L x^2)=_ ∧ E (fun x => L x^4)=_ at h
  rw [h.1,h.2]; constructor
  · dsimp only [v,m]; ring
  · intro bound; have nn := sum_nonneg (s := univ) (fun i _ => sub_nonneg.mpr (bound i))
    change 0 ≤ ∑ i,(3*(v i)^2-m i) at nn
    constructor
    · dsimp only [m,v] at nn; nlinarith only [nn,pow_nonneg (sq_nonneg c) 2]
    · constructor
      · intro e; change _-_-(∑ i,(3*(v i)^2-m i)) = _ at e
        have z : (∑ i,(3*(v i)^2-m i))=0 := by nlinarith only [e,nn,pow_nonneg (sq_nonneg c) 2]
        have cc : c^4=0 := by linarith only [e,z]
        refine ⟨(pow_eq_zero_iff (by decide : 4≠0)).mp cc,?_⟩
        intro i; exact (sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg
          (fun i _ => sub_nonneg.mpr (bound i))).mp z i (mem_univ _))).symm
      · rintro ⟨rfl,he⟩; change _-_-(∑ i,(3*(v i)^2-m i))=_; simp [he]

end MathlibExt.Complexity

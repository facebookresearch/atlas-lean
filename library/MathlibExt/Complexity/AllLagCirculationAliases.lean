/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Real Matrix
open scoped BigOperators Matrix

/-- **Every unordered lag table can be blind to a continuum of different walk directions.**
On eight named states there are strictly positive doubly stochastic matrices indexed by
an open real interval. For every pair of states and every lag, their summed forward
and backward transition probabilities coincide. One named oriented transition varies
strictly along the family, and no two family members are time reversals.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, uses finite probability spaces. The strictly
positive walk construction and its unordered-lag ambiguity are proved here. -/
theorem all_lag_circulation_aliases :
    ∃ P : ℝ → Matrix (Fin 4 × Bool) (Fin 4 × Bool) ℝ,
      (∀ t ∈ Set.Ioo (0:ℝ) 1,(∀ i j,0<P t i j) ∧ (∀ i,∑ j,P t i j=1) ∧
        (∀ j,∑ i,P t i j=1)) ∧
      (∀ t ∈ Set.Ioo (0:ℝ) 1,∀ u ∈ Set.Ioo (0:ℝ) 1,∀ n : ℕ,∀ i j,
        (P t^n) i j+(P t^n) j i=(P u^n) i j+(P u^n) j i) ∧
      (∀ t ∈ Set.Ioo (0:ℝ) 1,∀ u ∈ Set.Ioo (0:ℝ) 1,t<u →
        P t (1,true) (0,true)<P u (1,true) (0,true) ∧ P t≠(P u)ᵀ ∧
          ∀ k : ℕ,(P t^(2*k+1)) (1,true) (0,true)≠(P u^(2*k+1)) (1,true) (0,true)) := by
  let sg := fun b : Bool => if b then (1:ℝ) else -1
  let H : Matrix (Fin 4) (Fin 4) ℝ → Matrix (Fin 4 × Bool) (Fin 4 × Bool) ℝ := fun A i j =>
    1/8+sg i.2*sg j.2*A i.1 j.1
  let J := fun t : ℝ =>
    let b := sqrt (1-t^2)
    (!![0,-t,-b,0;t,0,0,b;b,0,0,-t;0,-b,t,0] : Matrix (Fin 4) (Fin 4) ℝ)
  have prod (A B : Matrix (Fin 4) (Fin 4) ℝ) : H A*H B=H ((2:ℝ) • (A*B)) := by
    ext ⟨i,s⟩ ⟨j,t⟩; rw [Matrix.mul_apply]
    cases s <;> cases t <;>
      simp [H,sg,Fintype.sum_prod_type,Fin.sum_univ_four,Matrix.mul_apply] <;> ring
  have square t (ht : t∈Set.Ioo (0:ℝ) 1) : J t*J t= -(1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    have rad : (sqrt (1-t^2))^2=1-t^2 := sq_sqrt (by
      nlinarith only [mul_nonneg ht.1.le (sub_nonneg.mpr ht.2.le),ht.2])
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [J,Matrix.mul_apply,Fin.sum_univ_four,Matrix.one_apply] <;> nlinarith only [rad]
  have skew t i j : J t i j= -J t j i := by fin_cases i <;> fin_cases j <;> simp [J]
  let r : ℝ := 1/16; let P := fun t => H (r • J t)
  let I := (1 : Matrix (Fin 4) (Fin 4) ℝ)
  have pos t (ht : t∈Set.Ioo (0:ℝ) 1) : ∀ i j,0<P t i j := by
    have b : sqrt (1-t^2)≤1 := (sqrt_le_iff).mpr ⟨by norm_num,by nlinarith only [sq_nonneg t]⟩
    have bounds i j : |J t i j|≤1 := by
      fin_cases i <;> fin_cases j <;>
        simp [J,abs_of_nonneg ht.1.le,abs_of_nonneg (sqrt_nonneg _),ht.2.le,b]
    intro ⟨i,s⟩ ⟨j,t'⟩; have lim := abs_le.mp (bounds i j)
    cases s <;> cases t' <;> dsimp [P,H,sg,r] <;> linarith only [lim.1,lim.2]
  have powers t (ht : t∈Set.Ioo (0:ℝ) 1) (k : ℕ) :
      P t^(2*k+1)=H (((-4*r^2)^k*r) • J t) ∧ P t^(2*k+2)=H (((-4*r^2)^k*(-2*r^2)) • I) := by
    have right (v : ℝ) : H (v • J t)*P t=H ((-2*v*r) • I) := by
      dsimp only [P]; rw [prod,Matrix.smul_mul,Matrix.mul_smul,square t ht,←smul_assoc,←smul_assoc]
      congr 1; ext i j; simp [I]
    have left (v : ℝ) : H (v • I)*P t=H ((2*v*r) • J t) := by
      dsimp only [P,I]; rw [prod,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul]; congr 1
      ext i j; simp; ring
    induction k with
    | zero =>
      simp only [Nat.mul_zero,Nat.zero_add,pow_zero,one_mul,pow_one]
      refine ⟨rfl,?_⟩; rw [pow_two]; change H (r • J t)*P t=_; rw [right]; ring_nf
    | succ k ih =>
      have odds : P t^(2*(k+1)+1)=H (((-4*r^2)^(k+1)*r) • J t) := by
        rw [show 2*(k+1)+1=2*k+2+1 by omega,pow_succ,ih.2,left,pow_succ]; ring_nf
      refine ⟨odds,?_⟩; rw [show 2*(k+1)+2=(2*(k+1)+1)+1 by omega,pow_succ,odds,right]; ring_nf
  refine ⟨P,?_,?_,?_⟩
  · intro t ht; refine ⟨pos _ ht,?_,?_⟩
    · intro ⟨i,s⟩; cases s <;> simp [P,H,sg,Fintype.sum_prod_type,Fin.sum_univ_four] <;> ring
    · intro ⟨i,s⟩; cases s <;> simp [P,H,sg,Fintype.sum_prod_type,Fin.sum_univ_four] <;> ring
  · intro t ht u hu n i j; rcases n with _|n
    · simp
    rcases Nat.even_or_odd n with ⟨k,h⟩|⟨k,h⟩
    · rw [show n+1=2*k+1 by omega,(powers t ht k).1,(powers u hu k).1]; dsimp [H]
      rw [skew t j.1 i.1,skew u j.1 i.1]; ring
    · rw [show n+1=2*k+2 by omega,(powers t ht k).2,(powers u hu k).2]
  · intro t ht u hu lt; constructor
    · change 1/8+1*1*(r*t)<1/8+1*1*(r*u); dsimp only [r]; linarith only [lt]
    · constructor
      · intro eq; have e := congrFun (congrFun eq (1,true)) (0,true)
        change 1/8+1*1*(r*t)=1/8+1*1*(r*(-u)) at e
        dsimp only [r] at e; linarith only [ht.1,hu.1,e]
      · intro k; rw [(powers t ht k).1,(powers u hu k).1]; intro eq
        change 1/8+1*1*(((-4*r^2)^k*r)*t)=1/8+1*1*(((-4*r^2)^k*r)*u) at eq
        have nz : (-4*r^2)^k*r≠0 := by dsimp only [r]; positivity
        simp only [one_mul,add_right_inj] at eq
        exact lt.ne (mul_left_cancel₀ nz eq)

end MathlibExt.Probability

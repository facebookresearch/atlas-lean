/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Set
open scoped BigOperators

private theorem triangleGap (n : ℕ) (p q : ℕ → ℝ) :
    let row := fun (p : ℕ → ℝ) (d : ℕ) => ∑ i ∈ range n,
      if d ≤ i then p i*((i+1-d:ℕ):ℝ)/((i+1:ℕ):ℝ)^2 else 0
    (∀ d<n,row p d=row q d) ↔ ∀ i<n,p i=q i := by
  classical
  intro row; constructor
  · intro h; have claim (m : ℕ) : ∀ i<n,n-i=m → p i=q i := by
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro i hi em; have e := h i hi; dsimp only [row] at e
        rw [←sub_eq_zero,←sum_sub_distrib,sum_eq_single i] at e
        · simp only [le_refl,ite_true,show i+1-i=1 by omega,Nat.cast_one,mul_one] at e
          exact (div_left_inj₀ (by positivity : (((i+1:ℕ):ℝ)^2)≠0)).mp (sub_eq_zero.mp e)
        · intro j mem ne; by_cases ij : i≤j
          · have hj := mem_range.mp mem; have eq := ih (n-j) (by omega) j hj rfl
            simp only [eq,sub_self]
          · simp [ij]
        · exact fun no => (no (mem_range.mpr hi)).elim
    exact fun i hi => claim (n-i) i hi rfl
  · intro eq d _; dsimp only [row]; exact sum_congr rfl fun i hi => by rw [eq i (mem_range.mp hi)]

/-- **Repeating the largest interval displacement resolves a hidden endpoint convention.**
An interval has $i+1$ integer slots with unknown law on $0\le i\le n$ and positive mass at
$n$. Independently include a further right endpoint with unknown probability $p$ strictly
between zero and one. Record the signed displacement of two ordered independent uniform
slots. In replicated pairs the nominal interval is shared. Independently of the interval, select
the reuse branch with probability $r\in[0,1]$. Given the branch and interval, toss one fresh
coin of bias $p$ for all replicas in the reuse branch, or independent coins of bias $p$ otherwise.
Given the resulting intervals, draw the ordered slot pairs independently across replicas.
Read the nonnegative bins of the single displacement law, and the chances that two and three
pairs all give the largest possible displacement $n+1$. These determine the effective
slot-count histogram. If $r<1$, they also identify the coin bias, reuse chance and every
nominal mass. With certain reuse they force certain reuse in every fit but only determine
the effective histogram; exchanging two interior Bernoulli factors can hide the nominal
law. The algebra permits unnormalized and even signed lower row weights in both models.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, describes finite product sampling. The
replicated endpoint convention and its calibration are derived here. -/
theorem endpoint_coin_displacement_replicas (n : ℕ) (p q : ℕ → ℝ) (b B r R : ℝ)
    (pmax : 0 < p n) (qmax : 0 < q n) (pb : b ∈ Ioo (0 : ℝ) 1) (pB : B ∈ Ioo (0 : ℝ) 1)
    (pr : r ∈ Icc (0 : ℝ) 1) (pR : R ∈ Icc (0 : ℝ) 1) :
    let eff := fun (p : ℕ → ℝ) (b : ℝ) (i : ℕ) =>
      (if i ≤ n then (1-b)*p i else 0)+(if i=0 then 0 else b*p (i-1))
    let read := fun (p : ℕ → ℝ) b d => ∑ i ∈ range (n+2),if d ≤ i then
      eff p b i*((i+1-d:ℕ):ℝ)/((i+1:ℕ):ℝ)^2 else 0
    let meter := fun (p : ℕ → ℝ) b r (j : ℕ) =>
      (1/((n+2:ℕ):ℝ)^2)^j*p n*(r*b+(1-r)*b^j)
    ((∀ d<n+2,read p b d=read q B d) ∧ meter p b r 2=meter q B R 2 ∧
      meter p b r 3=meter q B R 3) ↔
      ((r<1 ∧ r=R ∧ b=B ∧ ∀ i≤n,p i=q i) ∨
        (r=1 ∧ R=1 ∧ ∀ i<n+2,eff p b i=eff q B i)) := by
  intro eff read meter
  have single : (∀ d<n+2,read p b d=read q B d) ↔ ∀ i<n+2,eff p b i=eff q B i :=
    triangleGap (n+2) (eff p b) (eff q B)
  have top (z : ℕ → ℝ) c : eff z c (n+1)=c*z n := by simp [eff]
  have clean (z Z : ℕ → ℝ) (c : ℝ) (pc : c<1) (same : ∀ i<n+2,eff z c i=eff Z c i) :
      ∀ i≤n,z i=Z i := by
    intro i; induction i with
    | zero => intro h; have e := same 0 (by omega); simpa [eff,(sub_pos.mpr pc).ne'] using e
    | succ i ih =>
      intro h; have e := same (i+1) (by omega)
      simpa [eff,h,ih (by omega : i≤n),(sub_pos.mpr pc).ne'] using e
  have cap : 0<(1/((n+2:ℕ):ℝ)^2) := by positivity
  have atTop := fun (h : ∀ i<n+2,eff p b i=eff q B i) => h (n+1) (by omega)
  constructor
  · rintro ⟨one,pair,triple⟩; have eq := single.mp one; have m := atTop eq; rw [top,top] at m
    have sharedmass : 0<b*p n ∧ 0<B*q n := ⟨mul_pos pb.1 pmax,mul_pos pB.1 qmax⟩
    have extract j (e : meter p b r (j+1)=meter q B R (j+1)) : r+(1-r)*b^j=R+(1-R)*B^j := by
      dsimp only [meter] at e; rw [mul_assoc,mul_assoc,pow_succ b,pow_succ B] at e
      have z := mul_left_cancel₀ (pow_ne_zero _ cap.ne') e
      apply mul_left_cancel₀ sharedmass.2.ne'
      linear_combination z-(r+(1-r)*b^j)*m
    have x := extract 1 pair; have y := extract 2 triple; rw [pow_one,pow_one] at x
    by_cases stop : r=1
    · rw [stop] at x; have z : (1-R)*(1-B)=0 := by linear_combination x
      have rr := sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right (sub_pos.mpr pB.2).ne')
      exact Or.inr ⟨stop,rr.symm,eq⟩
    · have ps := lt_of_le_of_ne pr.2 stop
      have e : b=B := by
        apply mul_left_cancel₀ (mul_pos (sub_pos.mpr ps) (sub_pos.mpr pb.2)).ne'
        linear_combination (1+B)*x-y
      subst B; have rate : r=R := by
        apply mul_right_cancel₀ (sub_pos.mpr pb.2).ne'; linear_combination x
      exact Or.inl ⟨ps,rate,rfl,clean p q b pb.2 eq⟩
  · rintro (⟨_,rfl,rfl,h⟩|⟨rfl,rfl,h⟩)
    · refine ⟨single.mpr ?_,?_,?_⟩
      · intro i hi; by_cases l : i≤n
        · simp [eff,l,h i l,h (i-1) (by omega)]
        · simp [eff,l,h (i-1) (by omega)]
      all_goals dsimp only [meter]; rw [h n le_rfl]
    · have e := atTop h; rw [top,top] at e
      have meters j : meter p b 1 j=meter q B 1 j := by
        dsimp only [meter]; simp only [sub_self,zero_mul,add_zero,one_mul]
        linear_combination (1/((n+2:ℕ):ℝ)^2)^j * e
      exact ⟨single.mpr h,meters 2,meters 3⟩

end MathlibExt.Probability

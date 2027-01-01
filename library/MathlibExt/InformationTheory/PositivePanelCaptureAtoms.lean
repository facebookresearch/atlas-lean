/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

/-!
# Positive-only capture batches

Reading of the main theorem (not proved in Lean here): a proportion $u$ of individuals never
responds; among the others, a proportion $w$ succeeds with probability $a$ and the rest with
probability $b$, trials being independent given the individual. If batches of $n$ trials with
no success are discarded, then for $1\le j\le n$ and positive retention probability, $r_n(j)$
is the probability that the first $j$ trials of a retained batch all succeed.
-/

namespace InformationTheory

private noncomputable def capMom (w a b : ℝ) (k : ℕ) := w*a^k+(1-w)*b^k
private noncomputable def seen (n : ℕ) (w a b : ℝ) := 1-capMom w (1-a) (1-b) n
private noncomputable def capRead (n : ℕ) (w a b u : ℝ) (k : ℕ) :=
  (1-u)*capMom w a b k/((1-u)*seen n w a b)

private theorem cap_rec (w a b : ℝ) (k : ℕ) :
    capMom w a b (k+2)=(a+b)*capMom w a b (k+1)-a*b*capMom w a b k := by
  simp only [capMom,pow_succ]; ring

/-- **Positive-only capture batches identify two active rates but not the silent fraction.**
For a tuple $(w,a,b,u)$ of reals and natural numbers $n$, $j$, write
$$r_n(j)=\dfrac{(1-u)(wa^j+(1-w)b^j)}{(1-u)\,(1-w(1-a)^n-(1-w)(1-b)^n)}.$$
Let $0<w<1$, $0<a<b<1$ and $0\le u<1$, and likewise $0<W<1$, $0<A<B<1$ and $0\le U<1$. Then
$r_4(j)$ takes the same value at $(w,a,b,u)$ and at $(W,A,B,U)$ for each $j=1,2,3,4$ exactly
when $w=W$, $a=A$ and $b=B$, whatever $u$ and $U$ are. Moreover, $r_3(j)$ takes the same value
at $(3/4,1/4,3/4,0)$ and at $(64/91,1/8,2/3,1/2)$ for $j=1,2,3$, although their rate pairs
$(1/4,3/4)$ and $(1/8,2/3)$ differ.

Source: Polyanskiy and Wu, *Information Theory: From Coding to Learning*, author edition of
16 August 2024, Exercise I.24, p. 179, for independent Bernoulli trials conditional on a rate.
Proved here: recovery of the active classes after positive-only retention and a three-trial alias.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem positive_panel_capture_atoms (w a b u W A B U : ℝ)
    (pw : w ∈ Set.Ioo (0 : ℝ) 1) (pa : 0 < a) (ab : a < b) (ub : b < 1)
    (pW : W ∈ Set.Ioo (0 : ℝ) 1) (pA : 0 < A) (AB : A < B) (uB : B < 1)
    (pu : u ∈ Set.Ico (0 : ℝ) 1) (pU : U ∈ Set.Ico (0 : ℝ) 1) :
    let r := fun (n : ℕ) (w a b u : ℝ) (j : ℕ) =>
      (1-u)*(w*a^j+(1-w)*b^j)/((1-u)*(1-(w*(1-a)^n+(1-w)*(1-b)^n)))
    ((∀ j∈Finset.Icc 1 4,r 4 w a b u j=r 4 W A B U j) ↔ w=W ∧ a=A ∧ b=B) ∧
    (∀ j∈Finset.Icc 1 3,r 3 (3/4) (1/4) (3/4) 0 j=r 3 (64/91) (1/8) (2/3) (1/2) j) := by
  have pos {p x y : ℝ} (wp : p ∈ Set.Ioo (0:ℝ) 1) (hx : 0<x) (xy : x<y) (y1 : y<1) :
      0<seen 4 p x y := by
    have xx := pow_lt_one₀ (show 0≤1-x by linarith) (show 1-x<1 by linarith) (by norm_num : 4≠0)
    have yy := pow_lt_one₀ (show 0≤1-y by linarith) (show 1-y<1 by linarith) (by norm_num : 4≠0)
    dsimp [seen,capMom]; nlinarith only [mul_pos wp.1 (sub_pos.mpr xx),
      mul_pos (sub_pos.mpr wp.2) (sub_pos.mpr yy)]
  have s := pos pw pa ab ub; have t := pos pW pA AB uB
  have dep : 0<capMom w a b 1*capMom w a b 3-(capMom w a b 2)^2 := by
    have e : capMom w a b 1*capMom w a b 3-(capMom w a b 2)^2=w*(1-w)*a*b*(b-a)^2 := by
      dsimp [capMom]; ring
    rw [e]; exact mul_pos (mul_pos (mul_pos (mul_pos pw.1 (sub_pos.mpr pw.2)) pa)
      (lt_trans pa ab)) (sq_pos_of_pos (sub_pos.mpr ab))
  have cancel {p x y u : ℝ} (un : u<1) (j : ℕ) :
      capRead 4 p x y u j=capMom p x y j/seen 4 p x y := by
    dsimp [capRead]; rw [mul_div_mul_left _ _ (sub_pos.mpr un).ne']
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro obs
    let g := seen 4 W A B/seen 4 w a b
    have e (j : ℕ) (hj : j∈Finset.Icc 1 4) : capMom W A B j=g*capMom w a b j := by
      have h := obs j hj; change capRead 4 w a b u j=capRead 4 W A B U j at h
      rw [cancel pu.2,cancel pU.2,div_eq_div_iff s.ne' t.ne'] at h
      dsimp [g]; field_simp; linear_combination -h
    have gp : 0<g := div_pos t s
    have cr (k : ℕ) (hk : k∈Finset.Icc 1 2) :
        ((a+b)-(A+B))*capMom w a b (k+1)=(a*b-A*B)*capMom w a b k := by
      rw [Finset.mem_Icc] at hk
      have h := cap_rec W A B k
      rw [e (k+2) (by simp; omega),e (k+1) (by simp; omega),e k (by simp; omega),cap_rec] at h
      apply mul_left_cancel₀ gp.ne'; linear_combination h
    have h1 := cr 1 (by decide); have h2 := cr 2 (by decide)
    have z : ((a+b)-(A+B))*(capMom w a b 1*capMom w a b 3-(capMom w a b 2)^2)=0 := by
      linear_combination (capMom w a b 1)*h2-(capMom w a b 2)*h1
    have sum := sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right dep.ne')
    have prod : a*b=A*B := by
      rw [sum,sub_self,zero_mul] at h1
      have p : 0<capMom w a b 1 := by
        dsimp [capMom]; nlinarith [mul_pos pw.1 pa,mul_pos (sub_pos.mpr pw.2) (lt_trans pa ab)]
      exact sub_eq_zero.mp ((mul_eq_zero.mp h1.symm).resolve_right p.ne')
    have zz : (a-A)*(a-B)=0 := by linear_combination a*sum-prod
    rcases mul_eq_zero.mp zz with f|f
    · have aa := sub_eq_zero.mp f; have bb : b=B := by linarith only [sum,aa]
      subst A; subst B; have k := e 1 (by decide); have l := e 2 (by decide)
      dsimp [capMom] at k l
      have h : (g-1)*a*b=0 := by linear_combination l-(a+b)*k
      have rr := (mul_eq_zero.mp h).resolve_right (lt_trans pa ab).ne'
      have gg := sub_eq_zero.mp ((mul_eq_zero.mp rr).resolve_right pa.ne'); rw [gg] at k
      have q : (w-W)*(b-a)=0 := by linear_combination k
      exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp q).resolve_right (sub_pos.mpr ab).ne'),rfl,rfl⟩
    · exfalso; linarith only [sub_eq_zero.mp f,ab,AB,sum]
  · rintro ⟨rfl,rfl,rfl⟩ j _; change capRead 4 w a b u j=capRead 4 w a b U j
    rw [cancel pu.2,cancel pU.2]
  · intro j hj; simp only [Finset.mem_Icc] at hj; obtain ⟨h,k⟩ := hj
    interval_cases j <;> norm_num

end InformationTheory

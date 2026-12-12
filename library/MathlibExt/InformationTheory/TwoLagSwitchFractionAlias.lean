/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace InformationTheory

/-- **Two lagged disagreement rates can leave the sign of binary persistence ambiguous.**
For a stationary binary Markov chain let $c$ be twice its marginal Bernoulli variance and
$r$ its nontrivial transition eigenvalue. The lag-$k$ disagreement fraction is
$c(1-r^k)$. For $c>0$ and $-1<r<1$, the lag-three to lag-two ratio is $(1+r+r^2)/(1+r)$.
Two admissible pairs
with positive scale and persistence strictly between minus one and one give the same two
readings exactly when they coincide or their persistences obey $s=-r/(1+r)$ and their
scales compensate at lag two. Thus the two readings can agree between persistent and
alternating chains. Adding lag four to lags two and three distinguishes the pairs.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.3(d), p. 175 (time-homogeneous Markov chains).
Proved here: the two-lag ambiguity and its resolution by the next lag.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem two_lag_switch_fraction_alias (c d r s : ℝ) (hc : 0 < c) (hd : 0 < d)
    (hr : r ∈ Set.Ioo (-1 : ℝ) 1) (hs : s ∈ Set.Ioo (-1 : ℝ) 1) :
    let D := fun (a t : ℝ) (n : ℕ) => a*(1-t^n)
    let diag := fun (p t : ℝ) (n : ℕ) => p+(1-p)*t^n
    (∀ p t : ℝ,∀ n : ℕ,diag p t (n+1)=p*(1-t)+t*diag p t n ∧
      p*(1-diag p t n)+(1-p)*(p-p*t^n)=D (2*p*(1-p)) t n) ∧
    D c r 3/D c r 2=(1+r+r^2)/(1+r) ∧
    ((D c r 2=D d s 2 ∧ D c r 3=D d s 3) ↔
      (c=d ∧ r=s) ∨ (s= -r/(1+r) ∧ d=c*(1-r^2)/(1-s^2))) ∧
    ((D c r 2=D d s 2 ∧ D c r 3=D d s 3 ∧ D c r 4=D d s 4) ↔ c=d ∧ r=s) := by
  intro D diag
  have gap {t : ℝ} (h : t∈Set.Ioo (-1 : ℝ) 1) : 0<1-t^2 := by
    have u := sub_pos.mpr h.2; have v : 0<1+t := by linarith only [h.1]
    nlinarith only [mul_pos u v]
  have norm (a t : ℝ) (ap : 0<a) (h : t∈Set.Ioo (-1 : ℝ) 1) :
      D a t 3/D a t 2=(1+t+t^2)/(1+t) := by
    dsimp only [D]; have z := gap h; have p : 0<1+t := by linarith only [h.1]
    field_simp; ring
  have rp : 0<1+r := by linarith only [hr.1]
  have sp : 0<1+s := by linarith only [hs.1]
  have rc := gap hr; have sc := gap hs
  have zc : 0<D c r 2 := mul_pos hc rc; have zd : 0<D d s 2 := mul_pos hd sc
  have compat : (D c r 2=D d s 2 ∧ D c r 3=D d s 3) ↔
      (c=d ∧ r=s) ∨ (s= -r/(1+r) ∧ d=c*(1-r^2)/(1-s^2)) := by
    constructor
    · rintro ⟨two,three⟩; have eq := norm c r hc hr; rw [two,three,norm d s hd hs] at eq
      have q := (div_eq_div_iff sp.ne' rp.ne').mp eq
      have roots : (s-r)*(s*(1+r)+r)=0 := by linear_combination q
      rcases mul_eq_zero.mp roots with root|root
      · have sr := sub_eq_zero.mp root; subst s; exact Or.inl ⟨mul_right_cancel₀ rc.ne' two,rfl⟩
      · right; exact ⟨(eq_div_iff rp.ne').mpr (by linarith only [root]),
          (eq_div_iff sc.ne').mpr two.symm⟩
    · rintro (⟨rfl,rfl⟩|⟨root,scale⟩)
      · exact ⟨rfl,rfl⟩
      · have two : D c r 2=D d s 2 := ((eq_div_iff sc.ne').mp scale).symm
        have eq : (1+s+s^2)/(1+s)=(1+r+r^2)/(1+r) := by
          apply (div_eq_div_iff sp.ne' rp.ne').mpr
          linear_combination (s-r)*((eq_div_iff rp.ne').mp root)
        rw [←norm c r hc hr,←norm d s hd hs,two] at eq
        exact ⟨two,((div_left_inj₀ zd.ne').mp eq).symm⟩
  refine ⟨fun p t n => ⟨by dsimp only [diag]; rw [pow_succ]; ring,by dsimp only [D,diag]; ring⟩,
    norm c r hc hr,compat,⟨?_,?_⟩⟩
  · rintro ⟨two,three,four⟩; rcases compat.mp ⟨two,three⟩ with e|⟨root,_⟩
    · exact e
    · have fact a t : D a t 4=D a t 2*(1+t^2) := by dsimp only [D]; ring
      rw [fact,fact,two] at four; have sq := mul_left_cancel₀ zd.ne' four
      have z := (eq_div_iff rp.ne').mp root
      have s0 : s=r := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show s^2=r^2 by linarith only [sq]) with e|e
        · exact e
        · rw [e] at z ⊢; nlinarith only [z]
      rw [s0] at two; exact ⟨mul_right_cancel₀ rc.ne' two,s0.symm⟩
  · rintro ⟨rfl,rfl⟩; exact ⟨rfl,rfl,rfl⟩

end InformationTheory

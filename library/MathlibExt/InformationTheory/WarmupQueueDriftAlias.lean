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

/-- **A single warm-up reading can hide the direction of queue drift; a second tick separates it.**
At each tick independently propose $+1,-1,0$ with respective probabilities
$r(1-s)/(1+r)$, $(1-s)/(1+r)$ and $s$, where $r>0$, $r\ne1$ and $0<s<1$. An outward step
leaves the queue at that boundary, including at capacity one. A common meter reports the
full-buffer probability up to an arbitrary real floor and a positive gain. Read stationarity
at capacities one, two and three,
then read capacity one a tick after an empty start. A different ratio, with its own holding
probability and affine calibration, matches all four observations exactly when $r^2s<1$. Any
such rival has ratio $1/r$ and holding probability $r^2s$. It agrees at *every* steady capacity,
not only the three measured ones. At capacity one after an empty start the meters agree
at exactly one natural time: tick one. Waiting one extra tick, not adding capacity,
resolves the ambiguity.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Example 33.8, p. 641, studies convergence of a Markov chain
to equilibrium.
Proved here: the physical warm-up ambiguity boundary for a finite birth–death queue.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem warmup_queue_drift_alias (r s g b : ℝ) (rp : 0 < r)
    (ne : r ≠ 1)
    (si : s ∈ Set.Ioo (0 : ℝ) 1) (gp : 0 < g) :
    let Q:=fun x : ℝ => fun n : ℕ => (fun z : ℝ => x*z/(1+x*z))^[n] 1
    let T:=fun x y : ℝ => fun n : ℕ => Q x 1*(1-y^n)
    let fit:=fun x y G B : ℝ => x>0 ∧ x≠r ∧ y∈Set.Ioo (0:ℝ) 1 ∧ 0<G ∧
      (∀ n : ℕ,1≤n → n≤3 → b+g*Q r n=B+G*Q x n) ∧ b+g*T r s 1=B+G*T x y 1
    ((∃ x y G B,fit x y G B) ↔ r^2*s<1) ∧ ∀ x y G B,fit x y G B →
      x=1/r ∧ y=r^2*s ∧ (∀ n,b+g*Q r n=B+G*Q x n) ∧
        ∀ n : ℕ,(b+g*T r s n=B+G*T x y n ↔ n=1) := by
  intro Q T fit
  have step x n : Q x (n+1)=x*Q x n/(1+x*Q x n) := Function.iterate_succ_apply' _ _ _
  have qpos x (xp : 0<x) n : 0<Q x n := by
    induction n with
    | zero => norm_num [Q]
    | succ n h => rw [step]; positivity
  have one x : Q x 1=x/(1+x) := by simp [Q]
  have two x (xp : 0<x) : Q x 2=x^2/(1+x+x^2) := by rw [step,one]; field_simp
  have three x (xp : 0<x) : Q x 3=x^3/((1+x)*(1+x^2)) := by rw [step,two x xp]; field_simp; ring
  have mirror n : Q (1/r) n=r*Q r n+(1-r) := by
    induction n with
    | zero => simp [Q]
    | succ n ih =>
      rw [step,step,ih]; have pp:=qpos r rp n
      have keep : 1+1/r*(r*Q r n+(1-r))=(1+r*Q r n)/r := by field_simp; ring
      rw [keep]; field_simp; ring
  have cls x y G B (h : fit x y G B) : x=1/r ∧ y=r^2*s ∧ g=G*r ∧ b=B+G*(1-r) := by
    obtain ⟨xp,une,_,GG,st,tt⟩:=h
    have d1 z (zp : 0<z) : Q z 1-Q z 2=z/((1+z)*(1+z+z^2)) := by
      rw [one,two _ zp]; field_simp; ring
    have d2 z (zp : 0<z) : (Q z 2-Q z 3)*(1+z^2)=(Q z 1-Q z 2)*z := by
      rw [d1 _ zp,two _ zp,three _ zp]; field_simp; ring
    have p : 0<g*(Q r 1-Q r 2) := by rw [d1 _ rp]; positivity
    have eq : (r-x)*(1-r*x)=0 := by
      apply mul_left_cancel₀ p.ne'; rw [mul_zero]
      linear_combination g*(1+x^2)*( -(d2 r rp)) + G*(1+r^2)*(d2 x xp) +
        (1+r^2)*(1+x^2)*(st 2 (by decide) (by decide)-st 3 (by decide) (by decide)) -
        x*(1+r^2)*(st 1 (by decide) (by decide)-st 2 (by decide) (by decide))
    have xx : x=1/r := (eq_div_iff rp.ne').mpr (by
      have z:=(mul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr une.symm); linarith only [z])
    subst x; have u:=st 1 (by decide) (by decide); have v:=st 2 (by decide) (by decide)
    rw [mirror] at u v
    have rate : g=G*r := by
      have nz : Q r 1-Q r 2≠0 := by rw [d1 _ rp]; positivity
      apply mul_right_cancel₀ nz; linear_combination u-v
    have floor : b=B+G*(1-r) := by linear_combination u-Q r 1*rate
    dsimp only [T] at tt; rw [pow_one,pow_one,one,one] at tt
    have recip : (1/r)/(1+1/r)=1/(1+r) := by field_simp; ring
    rw [recip,rate,floor] at tt; field_simp at tt
    refine ⟨rfl,?_,rate,floor⟩; apply mul_left_cancel₀ GG.ne'; linear_combination tt
  constructor
  · constructor
    · rintro ⟨x,y,G,B,h⟩; rw [←(cls _ _ _ _ h).2.1]; exact h.2.2.1.2
    · intro pass; let G:=g/r; let B:=b-G*(1-r); have GG : 0<G := div_pos gp rp
      have cal : G*r=g := div_mul_cancel₀ _ rp.ne'
      refine ⟨1/r,r^2*s,G,B,by positivity,?_,⟨mul_pos (sq_pos_of_pos rp) si.1,pass⟩,GG,?_,?_⟩
      · intro same
        have k:=(div_eq_iff rp.ne').mp same; apply ne; nlinarith only [k,mul_self_pos.mpr rp.ne',rp]
      · intro n _ _; rw [mirror]; dsimp only [B]; linear_combination -(Q r n)*cal
      · dsimp only [T,B]; rw [pow_one,pow_one,one,one,←cal]
        rw [show (1/r)/(1+1/r)=1/(1+r) by field_simp; ring]; field_simp; ring
  · intro x y G B h; obtain ⟨rfl,rfl,gg,bb⟩:=cls _ _ _ _ h
    have station n : b+g*Q r n=B+G*Q (1/r) n := by rw [mirror,gg,bb]; ring
    refine ⟨rfl,rfl,station,?_⟩; intro n; constructor
    · intro eq; dsimp only [T] at eq; rw [mul_pow] at eq
      have scale : g*Q r 1=G*Q (1/r) 1*r^2 := by rw [one,one,gg]; field_simp; ring
      have z : r^2=(r^2)^n := by
        have kpos:=mul_pos h.2.2.2.1 (qpos (1/r) (by positivity) 1)
        apply mul_left_cancel₀ (mul_pos kpos (pow_pos si.1 n)).ne'
        linear_combination station 1-eq-s^n*scale
      have nr : r^2≠1 := by intro e; apply ne; nlinarith only [e,rp]
      apply pow_right_injective₀ (sq_pos_of_pos rp) nr; simpa only [pow_one] using z.symm
    · rintro rfl; exact h.2.2.2.2.2

end InformationTheory

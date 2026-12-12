/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Set

/-- **The least variation cost of a positive displacement of two sorted biases is quadratic.**
Among independent-bit pairs whose two sorted coordinates both change and whose maximum
bias displacement is at least $0<d<1$, the minimum total variation of the count laws
is $d^2$. One attaining example leaves the zero-count bin unchanged.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.23(a), pp. 37–38, asks for the density formula for total
variation on the cube. The sharp positive-displacement price for a two-bit count law is proved
here. -/
theorem two_bit_count_inverse_modulus (d : ℝ) (pd : 0 < d) (hd : d < 1) :
    let zero := fun p q : ℝ => (1-p)*(1-q); let one := fun p q : ℝ => p*(1-q)+(1-p)*q
    let tv := fun p q u v : ℝ => (|zero p q-zero u v|+|one p q-one u v|+|p*q-u*v|)/2
    let cost := fun p q u v : ℝ => max |p-u| |q-v|
    let data := {t : ℝ | ∃ p q u v : ℝ,0≤p ∧ p≤q ∧ q≤1 ∧ 0≤u ∧ u≤v ∧ v≤1 ∧ p≠u ∧ q≠v ∧
      d≤cost p q u v ∧ t=tv p q u v}
    IsLeast data (d^2) := by
  intro zero one tv cost data
  have bound p q u v (p0 : 0≤p) (pq : p≤q) (q1 : q≤1) (u0 : 0≤u) (uv : u≤v) (v1 : v≤1) :
      (cost p q u v)^2≤tv p q u v := by
    let T := tv p q u v; let x := zero p q-zero u v; let y := one p q-one u v; let z := p*q-u*v
    have sum : x+y+z=0 := by dsimp [x,y,z,one,zero]; ring
    have xx : |x|≤T := by
      have h := abs_add_le y z; rw [show y+z= -x by linarith only [sum],abs_neg] at h
      change _≤(|x|+|y|+|z|)/2; linarith only [h]
    have zz : |z|≤T := by
      have h := abs_add_le x y; rw [show x+y= -z by linarith only [sum],abs_neg] at h
      change _≤(|x|+|y|+|z|)/2; linarith only [h]
    have atPoint t (lo : 0≤t) (hi : t≤1) : |(t-p)*(t-q)-(t-u)*(t-v)|≤T := by
      rw [show (t-p)*(t-q)-(t-u)*(t-v)=t*x+(1-t)*z by dsimp [x,z,zero]; ring]
      calc _ ≤ |t*x|+|(1-t)*z| := abs_add_le ..
           _ ≤ t*T+(1-t)*T := by
             rw [abs_mul,abs_mul,abs_of_nonneg lo,abs_of_nonneg (sub_nonneg.mpr hi)]
             exact add_le_add (mul_le_mul_of_nonneg_left xx lo)
               (mul_le_mul_of_nonneg_left zz (sub_nonneg.mpr hi))
           _ = T := by ring
    have left : (p-u)^2≤T := by
      rcases le_total p u with l|r
      · have h := (abs_le.mp (atPoint p p0 (pq.trans q1))).1
        nlinarith only [h,mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr uv)]
      · have h := (abs_le.mp (atPoint u u0 (uv.trans v1))).2
        nlinarith only [h,mul_nonneg (sub_nonneg.mpr r) (sub_nonneg.mpr pq)]
    have right : (q-v)^2≤T := by
      rcases le_total q v with l|r
      · have h := (abs_le.mp (atPoint v (u0.trans uv) v1)).2
        nlinarith only [h,mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr pq)]
      · have h := (abs_le.mp (atPoint q (p0.trans pq) q1)).1
        nlinarith only [h,mul_nonneg (sub_nonneg.mpr r) (sub_nonneg.mpr uv)]
    dsimp only [cost]; rcases le_total |p-u| |q-v| with l|r
    · rw [max_eq_right l,sq_abs]; exact right
    · rw [max_eq_left r,sq_abs]; exact left
  refine ⟨⟨0,2*d-d^2,d,d,le_rfl,?_,?_,pd.le,le_rfl,hd.le,pd.ne,?_,?_,?_⟩,?_⟩
  · nlinarith only [mul_pos pd (sub_pos.mpr hd),pd]
  · nlinarith only [sq_nonneg (1-d)]
  · intro e; nlinarith only [e,mul_pos pd (sub_pos.mpr hd)]
  · apply le_trans _ (le_max_left ..); simp [abs_of_pos pd]
  · dsimp only [tv,zero,one]; ring_nf; simp [abs_of_nonneg (sq_nonneg d)]; ring
  · rintro t ⟨p,q,u,v,p0,pq,q1,u0,uv,v1,_,_,le,rfl⟩
    exact (pow_le_pow_left₀ pd.le le 2).trans (bound _ _ _ _ p0 pq q1 u0 uv v1)

end MathlibExt.Probability

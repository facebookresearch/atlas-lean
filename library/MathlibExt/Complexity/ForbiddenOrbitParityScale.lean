/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real

/-- **One forbidden reversal orbit restores the unread fourfold parity from six noisy pairs.**
Four signs have product one, with equal mass on opposite configurations. Index the
reversal orbits by the two pair signs $s_1s_2,s_1s_3$. The $(-1,-1)$ orbit has zero
mass; the others have distinct positive masses $A,B,C$ in order $(+,+),(+,-),(-,+)$.
The sign errors are mutually independent and independent of the latent signs. Their
attenuations are positive and unknown at each position. Only
the six pair means are measured. They determine the missing fourth-order mean and
the mass of each latent orbit, including when a pair mean vanishes.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Proposition 1.8, p. 25, expresses cube coefficients as inner products
with parity characters. Recovering the missing quartet attenuation product from one forbidden
reversal orbit is proved here. -/
theorem forbidden_orbit_parity_scale (A B C a b c d : ℝ) (tot : A + B + C = 1)
    (pA : 0 < A) (pB : 0 < B) (pC : 0 < C) (AB : A ≠ B) (BC : B ≠ C) (AC : A ≠ C)
    (pa : 0 < a) (pb : 0 < b) (pc : 0 < c) (pd : 0 < d) :
    let u := A+B-C; let v := A-B+C; let w := A-B-C
    let x := a*b*u; let X := c*d*u; let y := a*c*v; let Y := b*d*v
    let z := a*d*w; let Z := b*c*w
    let signed := fun t r : ℝ => if t<0 then -sqrt (t*r) else sqrt (t*r)
    let U := signed x X; let V := signed y Y; let W := signed z Z; let h := U+V-W
    0<h ∧ h^2=a*b*c*d ∧ (1+W/h)/2=A ∧ (1-V/h)/2=B ∧ (1-U/h)/2=C ∧
      U^2≠V^2 ∧ V^2≠W^2 ∧ U^2≠W^2 := by
  intro u v w x X y Y z Z signed U V W h
  let g := sqrt (a*b*c*d); have gp : 0<g := sqrt_pos.mpr (by positivity)
  have g2 : g^2=a*b*c*d := sq_sqrt (by positivity)
  have val (p q t : ℝ) (p0 : 0<p) (eq : p*q=a*b*c*d) : signed (p*t) (q*t)=g*t := by
    have sq : (p*t)*(q*t)=(g*t)^2 := by linear_combination t^2*(eq-g2)
    dsimp only [signed]; rw [sq,sqrt_sq_eq_abs]; split_ifs with s
    · have n : t<0 := lt_of_not_ge (fun h => (not_lt_of_ge (mul_nonneg p0.le h)) s)
      rw [abs_of_neg (mul_neg_of_pos_of_neg gp n),neg_neg]
    · have n : 0≤t := (mul_nonneg_iff_of_pos_left p0).mp (le_of_not_gt s)
      rw [abs_of_nonneg (mul_nonneg gp.le n)]
  have f : U=g*u := val _ _ _ (mul_pos pa pb) (by ring)
  have i : V=g*v := val _ _ _ (mul_pos pa pc) (by ring)
  have j : W=g*w := val _ _ _ (mul_pos pa pd) (by ring)
  have scale : h=g := by dsimp only [h]; rw [f,i,j]; dsimp only [u,v,w]; linear_combination g*tot
  rw [scale,f,i,j]; refine ⟨gp,g2,?_,?_,?_,?_,?_,?_⟩
  · dsimp only [w]; field_simp [gp.ne']; linarith only [tot]
  · dsimp only [v]; field_simp [gp.ne']; linarith only [tot]
  · dsimp only [u]; field_simp [gp.ne']; linarith only [tot]
  · intro eq; rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with e|e
    · have eq := mul_left_cancel₀ gp.ne' e; apply BC; dsimp only [u,v] at eq; linarith only [eq]
    · rw [←mul_neg] at e; have eq := mul_left_cancel₀ gp.ne' e
      dsimp only [u,v] at eq; linarith only [eq,pA]
  · intro eq; rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with e|e
    · have eq := mul_left_cancel₀ gp.ne' e; dsimp only [v,w] at eq; linarith only [eq,pC]
    · rw [←mul_neg] at e; have eq := mul_left_cancel₀ gp.ne' e
      apply AB; dsimp only [v,w] at eq; linarith only [eq]
  · intro eq; rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with e|e
    · have eq := mul_left_cancel₀ gp.ne' e; dsimp only [u,w] at eq; linarith only [eq,pB]
    · rw [←mul_neg] at e; have eq := mul_left_cancel₀ gp.ne' e
      apply AC; dsimp only [u,w] at eq; linarith only [eq]


end MathlibExt.Probability

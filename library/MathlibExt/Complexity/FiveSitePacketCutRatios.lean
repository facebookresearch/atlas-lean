/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability

private theorem outerScale (l L h p q t T : ℝ) (ph : 0 < h) (pp : 0 < p) (pq : 0 < q)
    (pt : 0 < t) (pT : 0 < T) (l0 : l = L)
    (f : l * t ^ 2 = (2 * t + h) * p * q)
    (g : L * T ^ 2 = (2 * T + h) * p * q) : t = T := by
  subst L
  apply mul_right_cancel₀ (mul_pos (mul_pos pp pq) (by positivity : 0<2*t*T+h*(t+T))).ne'
  linear_combination T^2*f-t^2*g

/-- **Four quartet ratios on five ordered sites calibrate an unknown polarity cut.**
A hidden cut falls in one of the four gaps of five ordered sites, with positive probabilities
summing to one. Use one fair common sign on each side. The pair of signs is independent of
the cut and has unknown positive correlation strictly below one. Each site has a private
positive multiplicative gain and
parity gains multiply. Let $a,b,c,d$ be the gap probabilities times one minus the correlation.
They are positive and their sum is below one. For each ordered quartet take one minus its
parity mean divided by the product of the parity means on its first and last pairs. For
pair-gap masses $x,y$ this is $xy/((1-x)(1-y))$. The quartets 1234, 1235, 1245 and 2345
alone determine all four scaled gaps, hence the correlation and the gap probabilities. A
four-site line need not suffice even with every proper and full raw parity reading and
strictly positive gains, as the regression demonstrates.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Theorem 2.49, p. 56, relates parity degree to noise response. The
hidden-cut correlation and gap calibration are derived here. -/
theorem five_site_packet_cut_ratios (a b c d A B C D : ℝ)
    (p : 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ a + b + c + d < 1)
    (q : 0 < A ∧ 0 < B ∧ 0 < C ∧ 0 < D ∧ A + B + C + D < 1) :
    let f := fun x y : ℝ => 1-(1-x-y)/((1-x)*(1-y))
    let read := fun a b c d => (f a c,f a (c+d),f a d,f b d)
    read a b c d=read A B C D ↔ a=A ∧ b=B ∧ c=C ∧ d=D := by
  intro f read
  let odds := fun x : ℝ => x/(1-x)
  have fact x y (hx : x<1) (hy : y<1) : f x y=odds x*odds y := by
    dsimp only [f,odds]; field_simp [(sub_pos.mpr hx).ne',(sub_pos.mpr hy).ne']; ring
  have pin x y (hx : x<1) (hy : y<1) (e : odds x=odds y) : x=y := by
    dsimp only [odds] at e
    have z := (div_eq_div_iff (sub_pos.mpr hx).ne' (sub_pos.mpr hy).ne').mp e
    linear_combination z
  have add x y (hx : x<1) (hy : y<1) (sum : x+y<1) :
      odds (x+y)*(1-odds x*odds y)=odds x+odds y+2*odds x*odds y := by
    dsimp only [odds]
    field_simp [(sub_pos.mpr hx).ne',(sub_pos.mpr hy).ne',(sub_pos.mpr sum).ne']; ring
  have poly t x y (z : ℝ) (h : z*(1-x*y)=x+y+2*x*y) :
      (t*z-t*x-t*y)*t^2=(2*t+t*z)*(t*x)*(t*y) := by linear_combination t^3*h
  obtain ⟨pa,pb,pc,pd,room⟩ := p; obtain ⟨pA,pB,pC,pD,Room⟩ := q
  have bounds : a<1 ∧ b<1 ∧ c<1 ∧ d<1 ∧ c+d<1 := by
    exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
  have Bounds : A<1 ∧ B<1 ∧ C<1 ∧ D<1 ∧ C+D<1 := by
    exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
  obtain ⟨ca,cb,cc,cd,cs⟩ := bounds; obtain ⟨cA,cB,cC,cD,cS⟩ := Bounds
  have pos x (p : 0<x) (h : x<1) : 0<odds x := div_pos p (sub_pos.mpr h)
  constructor
  · intro e; dsimp only [read] at e; simp only [Prod.mk.injEq] at e; obtain ⟨r,s,t,v⟩ := e
    rw [fact _ _ ca cc,fact _ _ cA cC] at r; rw [fact _ _ ca cs,fact _ _ cA cS] at s
    rw [fact _ _ ca cd,fact _ _ cA cD] at t; rw [fact _ _ cb cd,fact _ _ cB cD] at v
    have small := poly (odds a) _ _ _ (add c d cc cd cs)
    have large := poly (odds A) _ _ _ (add C D cC cD cS)
    rw [←s,←r,←t] at large
    have x := outerScale _ _ _ _ _ _ _ (mul_pos (pos a pa ca) (pos _ (add_pos pc pd) cs))
      (mul_pos (pos a pa ca) (pos c pc cc)) (mul_pos (pos a pa ca) (pos d pd cd))
      (pos a pa ca) (pos A pA cA) rfl small large
    rw [←x] at r t; have z := mul_left_cancel₀ (pos a pa ca).ne' r
    have w := mul_left_cancel₀ (pos a pa ca).ne' t; rw [←w] at v
    exact ⟨pin _ _ ca cA x,pin _ _ cb cB (mul_right_cancel₀ (pos d pd cd).ne' v),
      pin _ _ cc cC z,pin _ _ cd cD w⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩; rfl

end MathlibExt.Probability

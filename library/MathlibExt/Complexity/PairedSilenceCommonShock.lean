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

/-- **Two exposure lengths separate shared arrivals from correlated detector outages.**
For a unit exposure let $x,y\in(0,1)$ be marginal silence probabilities and $z$ the simultaneous
silence probability. Independent, identically distributed paired Poisson increments over
successive unit intervals square each silence probability for a double exposure. Availability
probabilities $a,b>0$ and joint availability $h>0$ are the same at both durations. Detector
availabilities are independent of arrivals, but need not be independent of each other. The
exact individual and joint hit probabilities at both durations, not single samples, identify
$x,y,z,a,b,h$. This includes common-shock
models where $xy\le z\le\min(x,y)$, without observing either detector on empty runs.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.24, p. 237, treats independent bits with coordinate-specific
biases. Identification of a common Poisson shock in paired hit indicators with correlated
detector availability is proved here. -/
theorem paired_silence_common_shock (x y z a b h X Y Z A B H : ℝ)
    (px : x ∈ Ioo (0 : ℝ) 1) (py : y ∈ Ioo (0 : ℝ) 1) (pX : X ∈ Ioo (0 : ℝ) 1)
    (pY : Y ∈ Ioo (0 : ℝ) 1) (low : x * y ≤ z) (high : z ≤ min x y)
    (Low : X * Y ≤ Z) (High : Z ≤ min X Y) (pa : 0 < a) (pb : 0 < b) (ph : 0 < h)
     :
    let R := fun (n : ℕ) (x y z a b h : ℝ) => (a*(1-x^n),b*(1-y^n),h*(1-x^n-y^n+z^n))
    ((R 1 x y z a b h=R 1 X Y Z A B H ∧ R 2 x y z a b h=R 2 X Y Z A B H) ↔
      x=X ∧ y=Y ∧ z=Z ∧ a=A ∧ b=B ∧ h=H) := by
  intro R; constructor
  · rintro ⟨one,two⟩; dsimp only [R,pow_one] at one; dsimp only [R] at two
    obtain ⟨l,k,m⟩ := (show _ ∧ _ ∧ _ by simpa only [Prod.mk.injEq] using one)
    obtain ⟨L,K,M⟩ := (show _ ∧ _ ∧ _ by simpa only [Prod.mk.injEq] using two)
    have fit (u v d D : ℝ) (hu : u<1) (p : 0<d) (e : d*(1-u)=D*(1-v))
        (f : d*(1-u^2)=D*(1-v^2)) : u=v ∧ d=D := by
      have n : (u-v)*(d*(1-u))=0 := by linear_combination f-(1+v)*e
      have eq := sub_eq_zero.mp ((mul_eq_zero.mp n).resolve_right (mul_pos p (sub_pos.mpr hu)).ne')
      subst v; exact ⟨rfl,mul_right_cancel₀ (sub_pos.mpr hu).ne' e⟩
    simp only [pow_one] at l k m
    obtain ⟨rfl,rfl⟩ := fit x X a A px.2 pa l L
    obtain ⟨rfl,rfl⟩ := fit y Y b B py.2 pb k K
    let D := fun v : ℝ => 1-x-y+v; let N := fun v : ℝ => 1-x^2-y^2+v^2
    have pos v (l : x*y≤v) : 0<D v := by
      dsimp only [D]; nlinarith only [mul_pos (sub_pos.mpr px.2) (sub_pos.mpr py.2),l]
    have mono : StrictAntiOn (fun v => N v/D v) (Icc (x*y) (min x y)) := by
      intro i hi j hj ij; apply (div_lt_div_iff₀ (pos j hj.1) (pos i hi.1)).mpr
      have bound (x y : ℝ) (xx : x≤y) (y1 : y<1) (x1 : x<1) (li : i≤x) (lj : j≤x)
          (ip : 0<1-x-y+i) : 0<1-x^2-y^2-(1-x-y)*(i+j)-i*j := by
        have a := mul_nonneg (sub_nonneg.mpr lj) ip.le
        have b := mul_nonneg (sub_nonneg.mpr li) (sub_nonneg.mpr y1.le)
        have c := mul_pos (sub_pos.mpr y1) (show 0<1+y-2*x by linarith only [xx,x1])
        linarith only [a,b,c]
      have bnd : 0<1-x^2-y^2-(1-x-y)*(i+j)-i*j := by
        rcases le_total x y with l|l
        · exact bound x y l py.2 px.2 (hi.2.trans (min_le_left ..))
            (hj.2.trans (min_le_left ..)) (pos i hi.1)
        · have w := bound y x l px.2 py.2 (hi.2.trans (min_le_right ..))
            (hj.2.trans (min_le_right ..)) (by dsimp only [D] at *; linarith only [pos i hi.1])
          linarith only [w]
      dsimp only [N,D]; nlinarith only [mul_pos (sub_pos.mpr ij) bnd]
    have eq : N z/D z=N Z/D Z := by
      change h*D z=H*D Z at m; change h*N z=H*N Z at M
      apply (div_eq_div_iff (pos _ low).ne' (pos _ Low).ne').mpr
      apply mul_left_cancel₀ ph.ne'; linear_combination D Z*M-N Z*m
    have mid := mono.injOn ⟨low,high⟩ ⟨Low,High⟩ eq; subst Z
    exact ⟨rfl,rfl,rfl,rfl,rfl,mul_right_cancel₀ (pos _ low).ne' m⟩
  · rintro ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩; exact ⟨rfl,rfl⟩

end MathlibExt.Probability

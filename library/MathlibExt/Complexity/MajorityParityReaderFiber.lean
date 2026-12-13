/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Polynomial Set

private theorem threeNames (a b c A B D : ℝ) (s : a + b + c = A + B + D)
    (p : a * b + b * c + a * c = A * B + B * D + A * D) (q : a * b * c = A * B * D) :
    ([a,b,c] : Multiset ℝ)=[A,B,D] := by
  let f := fun x : ℝ => X-C x
  have Csum := congrArg (C : ℝ → ℝ[X]) s
  have Cpair := congrArg (C : ℝ → ℝ[X]) p
  have Cprod := congrArg (C : ℝ → ℝ[X]) q
  simp only [map_add,map_mul] at Csum Cpair Cprod
  have prod : (Multiset.map f ([a,b,c] : Multiset ℝ)).prod=
      (Multiset.map f ([A,B,D] : Multiset ℝ)).prod := by
    simp [f]; linear_combination -X^2*Csum+X*Cpair-Cprod
  simpa only [f,roots_multiset_prod_X_sub_C] using congrArg roots prod

private theorem pairFit (x y z s t p q v h : ℝ) (sum : x + y = s) (prod : x * y = t)
    (hs : s = p - z + z * t) (hh : h = 1 + z ^ 2 - p * z)
    (ht : t * h = v - z * (p - z)) (hv : v = (p ^ 2 - q) / 2) :
    x^1+y^1+z^1-(x*y*z)^1=p ∧ x^2+y^2+z^2-(x*y*z)^2=q := by
  have one : x+y+z-x*y*z=p := by rw [sum,prod,hs]; ring
  have pair : x*y+(x+y)*z-p*(x*y*z)=v := by
    rw [prod,sum,hs]; rw [hh] at ht; linear_combination ht
  constructor
  · simpa only [pow_one] using one
  · have id : p^2-(x^2+y^2+z^2-(x*y*z)^2)=2*(x*y+(x+y)*z-p*(x*y*z)) := by
      rw [←one]; ring
    rw [pair] at id; linarith only [id,hv]

private theorem rootBounds (s t : ℝ) (d : 4 * t ≤ s ^ 2) (l : -2 < s) (u : s < 2)
    (p : 0 < 1 - s + t) (m : 0 < 1 + s + t) : ∃ x y : ℝ, |x|<1 ∧ |y|<1 ∧ x+y=s ∧ x*y=t := by
  let w := Real.sqrt (s^2-4*t)
  have w0 : 0≤w := Real.sqrt_nonneg _
  have w2 : w^2=s^2-4*t := Real.sq_sqrt (sub_nonneg.mpr d)
  have lo : w<2+s := by
    by_contra! h; nlinarith only [m,w2,mul_self_le_mul_self (by linarith only [l]) h]
  have hi : w<2-s := by
    by_contra! h; nlinarith only [p,w2,mul_self_le_mul_self (by linarith only [u]) h]
  exact ⟨(s-w)/2,(s+w)/2,abs_lt.mpr ⟨by linarith,by linarith⟩,
    abs_lt.mpr ⟨by linarith,by linarith⟩,by ring,by linear_combination -w2/4⟩

/-- **Majority reports of three parity readers need a third degree to resolve their rates.**
Three independent signed cube-noise readers have retentions strictly between minus one and
one, possibly equal or zero. At each degree, multiply each parity report by the clean
parity. Only twice the mean majority of these relative signs is read. Given degrees one
and two, a proposed third-reader retention $z$
in that interval is feasible exactly under the following real-root test. Set $P,Q$ to the
two readings, $B=(P^2-Q)/2$, $H=1+z^2-Pz$, $t=(B-z(P-z))/H$ and $s=P-z+zt$.
One needs $H>0$, $s^2\ge4t$, $-2<s<2$ and $1\pm s+t>0$ for both signs. The remaining
two rates then have sum $s$ and product $t$. Adding the degree-three majority mean determines
the complete unordered triple, including multiplicities, without a separately calibrated reader.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Theorem 2.49, p. 56, gives parity attenuation under Boolean noise. The
majority-only three-reader ambiguity and its recovery test are derived here. -/
theorem majority_parity_reader_fiber (a b c : ℝ) (ha : |a| < 1) (hb : |b| < 1) (hc : |c| < 1) :
    let R := fun (a b c : ℝ) (k : ℕ) => a^k+b^k+c^k-(a*b*c)^k
    let P := R a b c 1; let Q := R a b c 2; let V := (P^2-Q)/2
    let fit := fun x y z => R x y z 1=P ∧ R x y z 2=Q
    (∀ z : ℝ,|z|<1 → let H := 1+z^2-P*z; let t := (V-z*(P-z))/H; let s := P-z+z*t
      ((∃ x y,|x|<1 ∧ |y|<1 ∧ fit x y z) ↔ 0<H ∧ 4*t≤s^2 ∧ -2<s ∧ s<2 ∧
        0<1-s+t ∧ 0<1+s+t) ∧ (∀ x y,|x|<1 → |y|<1 → fit x y z → x+y=s ∧ x*y=t)) ∧
      ∀ x y z : ℝ,fit x y z → R x y z 3=R a b c 3 → ([x,y,z] : Multiset ℝ)=[a,b,c] := by
  intro R P Q V fit
  have safe (x y : ℝ) (hx : |x|<1) (hy : |y|<1) : 0<1-x*y := by
    apply sub_pos.mpr; apply (le_abs_self _).trans_lt; rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg x) hy.le).trans_lt hx
  have calcV x y z (h : fit x y z) : V=x*y+y*z+x*z-P*(x*y*z) := by
    obtain ⟨l,m⟩ := h; dsimp only [V]; rw [←l,←m]; dsimp only [R]; ring
  have names x y z (hx : |x|<1) (hy : |y|<1) (hz : |z|<1) (h : fit x y z) :
      let H := 1+z^2-P*z; let t := (V-z*(P-z))/H
      0<H ∧ x+y=P-z+z*t ∧ x*y=t := by
    intro H t; have l := h.1; dsimp only [R,pow_one] at l
    have ident : H=(1-x*z)*(1-y*z) := by dsimp only [H]; rw [←l]; ring
    have ph : 0<H := ident ▸ mul_pos (safe _ _ hx hz) (safe _ _ hy hz)
    have prod : x*y=t := (eq_div_iff ph.ne').mpr (by
      dsimp only [H]; rw [calcV _ _ _ h,←l]; ring)
    exact ⟨ph,by rw [←prod,←l]; ring,prod⟩
  constructor
  · intro z hz H t s; refine ⟨?_,?_⟩
    · constructor
      · rintro ⟨x,y,hx,hy,h⟩; obtain ⟨ph,one,two⟩ := names x y z hx hy hz h
        change x+y=s at one; change x*y=t at two; rw [←one,←two]
        obtain ⟨lx,ux⟩ := abs_lt.mp hx; obtain ⟨ly,uy⟩ := abs_lt.mp hy
        refine ⟨ph,by nlinarith only [sq_nonneg (x-y)],by linarith,by linarith,?_,?_⟩
        · nlinarith only [mul_pos (sub_pos.mpr ux) (sub_pos.mpr uy)]
        · nlinarith only [mul_pos (show 0<1+x by linarith only [lx]) (show 0<1+y by linarith)]
      · rintro ⟨ph,d,l,u,p,m⟩
        obtain ⟨x,y,hx,hy,sum,prod⟩ := rootBounds s t d l u p m
        exact ⟨x,y,hx,hy,pairFit x y z s t P Q V H sum prod rfl rfl (div_mul_cancel₀ _ ph.ne') rfl⟩
    · intro x y hx hy h; exact (names x y z hx hy hz h).2
  · intro x y z h e3
    have fit0 : fit a b c := ⟨rfl,rfl⟩
    have den : 1-V=(1-a*b)*(1-b*c)*(1-a*c) := by rw [calcV _ _ _ fit0]; dsimp only [P,R]; ring
    have nz : 1-V≠0 := den ▸
      mul_ne_zero (mul_ne_zero (safe _ _ ha hb).ne' (safe _ _ hb hc).ne') (safe _ _ ha hc).ne'
    have third x y z (h : fit x y z) : 6*(1-V)*(x*y*z)=P^3-3*P*Q+2*R x y z 3 := by
      dsimp only [V]; rw [←h.1,←h.2]; dsimp only [R]; ring
    have d : x*y*z=a*b*c := by
      apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (6:ℝ)≠0) nz)
      rw [third _ _ _ h,third _ _ _ fit0,e3]
    apply threeNames _ _ _ _ _ _ _ _ d
    · have m := h.1; dsimp only [P,R,pow_one] at m; rw [d] at m; linarith
    · have m := (calcV _ _ _ h).symm.trans (calcV _ _ _ fit0); rw [d] at m; linarith only [m]

end MathlibExt.Probability

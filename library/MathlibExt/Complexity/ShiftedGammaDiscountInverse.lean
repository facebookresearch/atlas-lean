/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Set

/-- **Three Laplace discounts identify the delay, scale and shape of a shifted gamma law.**
A gamma wait of positive scale $b$ and shape $k$ follows a fixed delay $m$. Its
transform at $t$ is $e^{-mt}(1+bt)^{-k}$. Reading any three distinct positive
discounts identifies all three parameters. No moment or observation at a negative
discount is needed, and the scale need not be known in advance.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, sets up laws and expectations in the finite
product setting; p. 208 also discusses extending the setting beyond finite alphabets. The
waiting-time transform inverse is proved here. -/
theorem shifted_gamma_discount_inverse (m b k M B K x y z : ℝ) (pb : 0 < b) (pB : 0 < B)
    (pk : 0 < k) (px : 0 < x) (xy : x < y) (yz : y < z) :
    let L := fun m b k t : ℝ => exp (-m*t)*(1+b*t)^(-k)
    ((L m b k x=L M B K x ∧ L m b k y=L M B K y ∧ L m b k z=L M B K z) ↔
      m=M ∧ b=B ∧ k=K) := by
  intro L
  let f := fun t : ℝ => (M-m)*t+K*log (1+B*t)-k*log (1+b*t)
  let g := fun t : ℝ => M-m+K*B/(1+B*t)-k*b/(1+b*t)
  have pos (b t : ℝ) (p : 0<b) (h : 0≤t) : 0<1+b*t := by nlinarith only [mul_nonneg p.le h]
  have read t (ht : 0≤t) (e : L m b k t=L M B K t) : f t=0 := by
    have h := congrArg log e; dsimp only [L] at h
    rw [log_mul (exp_pos _).ne' (rpow_pos_of_pos (pos b t pb ht) _).ne',
      log_mul (exp_pos _).ne' (rpow_pos_of_pos (pos B t pB ht) _).ne',log_exp,log_exp,
      log_rpow (pos b t pb ht),log_rpow (pos B t pB ht)] at h
    dsimp only [f]; linear_combination h
  have lin (a t : ℝ) : HasDerivAt (fun u : ℝ => 1+a*u) a t := by
    convert ((hasDerivAt_id t).const_mul a).const_add 1 using 1 <;> simp
  have deriv t (ht : 0≤t) : HasDerivAt f (g t) t := by
    have h := ((((hasDerivAt_id t).const_mul (M-m)).add
      (((lin B t).log (pos B t pB ht).ne').const_mul K)).sub
        (((lin b t).log (pos b t pb ht).ne').const_mul k))
    convert h using 1
    · funext u; rfl
    · dsimp only [g]; ring
  have rolle (l r : ℝ) (hl : 0≤l) (lt : l<r) (e : f l=f r) : ∃ u∈Ioo l r,g u=0 := by
    exact exists_hasDerivAt_eq_zero lt
      (fun t ht => (deriv t (hl.trans ht.1)).continuousAt.continuousWithinAt) e
      (fun t ht => deriv t (hl.trans ht.1.le))
  let A := (M-m)*b*B; let C := (M-m)*(b+B)+(K-k)*b*B; let D := M-m+K*B-k*b
  have poly t (ht : 0≤t) (e : g t=0) : A*t^2+C*t+D=0 := by
    dsimp only [g] at e; field_simp [(pos b t pb ht).ne',(pos B t pB ht).ne'] at e
    dsimp only [A,C,D]; linear_combination e
  constructor
  · rintro ⟨e1,e2,e3⟩; have py := px.trans xy; have pz := py.trans yz
    have f0 : f 0=0 := by simp [f]
    obtain ⟨u,hu,gu⟩ := rolle 0 x le_rfl px (f0.trans (read x px.le e1).symm)
    obtain ⟨v,hv,gv⟩ := rolle x y px.le xy ((read x px.le e1).trans (read y py.le e2).symm)
    obtain ⟨w,hw,gw⟩ := rolle y z py.le yz ((read y py.le e2).trans (read z pz.le e3).symm)
    have U := poly u hu.1.le gu; have V := poly v (px.trans hv.1).le gv
    have W := poly w (py.trans hw.1).le gw
    have sec l r (ne : l≠r) (hl : A*l^2+C*l+D=0) (hr : A*r^2+C*r+D=0) : A*(l+r)+C=0 := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr ne); linear_combination hl-hr
    have uv := hu.2.trans hv.1; have vw := hv.2.trans hw.1
    have j := sec u v uv.ne U V; have h := sec v w vw.ne V W
    have zero : A=0 := by
      apply mul_right_cancel₀ (sub_ne_zero.mpr (uv.trans vw).ne); linear_combination j-h
    have time : M=m := by
      have v := (mul_eq_zero.mp zero).resolve_right pB.ne'
      exact sub_eq_zero.mp ((mul_eq_zero.mp v).resolve_right pb.ne')
    rw [zero,zero_mul,zero_add] at j; have cz : K=k := by
      dsimp only [C] at j; rw [time,sub_self,zero_mul,zero_add] at j
      have v := (mul_eq_zero.mp j).resolve_right pB.ne'
      exact sub_eq_zero.mp ((mul_eq_zero.mp v).resolve_right pb.ne')
    rw [zero,j] at U; dsimp only [D] at U; rw [time,cz] at U
    refine ⟨time.symm,mul_left_cancel₀ pk.ne' ?_,cz.symm⟩; linarith only [U]
  · rintro ⟨rfl,rfl,rfl⟩; exact ⟨rfl,rfl,rfl⟩

end MathlibExt.Probability

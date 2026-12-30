/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.BinomialTail
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real ProbabilityTheory Set

/-- **Peak and least coverage of an interior binomial count band.**
For $n=k+d+m+1$ independent tosses, accept counts from $k+1$ through $k+d$,
where $k,m$ are nonnegative integers and $d>0$ is an integer. The acceptance chance
as a function of the common bias rises strictly up to a unique peak and then falls
strictly. The odds at the peak have $d$-th power equal to the ratio of the two
boundary coefficients $\binom{n-1}{k}/\binom{n-1}{k+d}$. On any closed interval of
biases, even if it contains the peak, the least coverage is the smaller endpoint value.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.31(a), p. 239, asks about sampling a uniform Hamming layer, a
path prefix, and bits at a shared random bias. The peak and least coverage over an interval for
a fixed interior count band are proved here. -/
theorem binomial_band_least_coverage (k d m : ℕ) (pd : 0 < d) :
    let n := k+d+m+1
    let H := fun x : ℝ => binomTail n (k+1) x-binomTail n (k+d+1) x
    let a := ((n-1).choose k : ℝ)
    let b := ((n-1).choose (k+d) : ℝ)
    let r := (a/b)^((d:ℝ)⁻¹)
    let t := r/(1+r)
    t∈Ioo (0:ℝ) 1 ∧ StrictMonoOn H (Icc 0 t) ∧ StrictAntiOn H (Icc t 1) ∧
      ∀ l h,l∈Icc (0:ℝ) 1 → h∈Icc (0:ℝ) 1 → l≤h →
        IsLeast (H '' Icc l h) (min (H l) (H h)) := by
  intro n H a b r t
  have pa : 0<a := Nat.cast_pos.mpr (Nat.choose_pos (by dsimp [n]; omega))
  have pb : 0<b := Nat.cast_pos.mpr (Nat.choose_pos (by dsimp [n]; omega))
  have pr : 0<r := rpow_pos_of_pos (div_pos pa pb) _
  have den : 0<1+r := by linarith
  have pt : 0<t := div_pos pr den
  have qt : t<1 := (div_lt_one den).mpr (by linarith)
  have powr : r^d=a/b := rpow_inv_natCast_pow (div_pos pa pb).le pd.ne'
  have der x : HasDerivAt H
      ((n:ℝ)*x^k*(1-x)^m*(a*(1-x)^d-b*x^d)) x := by
    have h := (hasDerivAt_binomTail (n := n) (k := k+1) (by omega) (by dsimp [n]; omega) x).fun_sub
      (hasDerivAt_binomTail (n := n) (k := k+d+1) (by omega) (by dsimp [n]; omega) x)
    convert h using 1
    rw [show n-(k+1)=m+d by dsimp [n]; omega,show n-(k+d+1)=m by dsimp [n]; omega]
    simp only [Nat.add_sub_cancel,pow_add]; dsimp only [a,b]; ring
  have fac x (px : 0<x) (qx : x<1) : 0<(n:ℝ)*x^k*(1-x)^m := by dsimp only [n]; positivity
  have rel x : b*(r*(1-x))^d=a*(1-x)^d := by rw [mul_pow,powr]; field_simp
  have inc : StrictMonoOn H (Icc 0 t) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..)
      (fun x _ => (der x).continuousAt.continuousWithinAt)
    intro x hx; rw [interior_Icc] at hx; rw [(der x).deriv]
    apply mul_pos (fac x hx.1 (hx.2.trans qt))
    have less := (lt_div_iff₀ den).mp hx.2
    have e : x<r*(1-x) := by linarith only [less]
    have z := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ e hx.1.le pd.ne') pb
    rw [rel] at z; exact sub_pos.mpr z
  have dec : StrictAntiOn H (Icc t 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc ..)
      (fun x _ => (der x).continuousAt.continuousWithinAt)
    intro x hx; rw [interior_Icc] at hx; rw [(der x).deriv]
    apply mul_neg_of_pos_of_neg (fac x (pt.trans hx.1) hx.2)
    have more := (div_lt_iff₀ den).mp hx.1
    have e : r*(1-x)<x := by linarith only [more]
    have z := mul_lt_mul_of_pos_left
      (pow_lt_pow_left₀ e (mul_nonneg pr.le (sub_pos.mpr hx.2).le) pd.ne') pb
    rw [rel] at z; exact sub_neg.mpr z
  refine ⟨⟨pt,qt⟩,inc,dec,?_⟩; intro l h hl hh lh; constructor
  · rcases le_total (H l) (H h) with le|le
    · exact ⟨l,⟨le_rfl,lh⟩,(min_eq_left le).symm⟩
    · exact ⟨h,⟨lh,le_rfl⟩,(min_eq_right le).symm⟩
  · rintro _ ⟨x,hx,rfl⟩; rcases le_total x t with xt|tx
    · exact (min_le_left ..).trans (inc.monotoneOn ⟨hl.1,hx.1.trans xt⟩ ⟨hl.1.trans hx.1,xt⟩ hx.1)
    · exact (min_le_right ..).trans (dec.antitoneOn ⟨tx,hx.2.trans hh.2⟩ ⟨tx.trans hx.2,hh.2⟩ hx.2)

end MathlibExt.Probability

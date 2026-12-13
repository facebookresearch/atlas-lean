/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Set Finset
open scoped BigOperators

/-- **A randomized exposure retains a positive singleton guarantee at arbitrarily separated rates.**
The unknown Poisson rate is either one or $m^2$, where $m\ge1$. A single deterministic
exposure has worst-rate singleton chance at most $\max(1/m,m\exp(-m))$. Randomizing
equally between the individual optima guarantees $1/(2e)$, while no finite exposure
lottery can exceed this by more than half that vanishing deterministic bound.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, introduces sampling from finite probability
laws. The worst-rate inspection design and its sharp asymptotic value are proved here. -/
theorem separated_rate_inspection (m : ℝ) (hm : 1 ≤ m) :
    let f := fun x : ℝ => x*exp (-x); let E := max (1/m) (f m)
    (∀ t≥0,min (f t) (f (m^2*t))≤E) ∧
      exp (-1)/2≤min ((f 1+f (1/m^2))/2) ((f (m^2)+f 1)/2) ∧
      ∀ {I : Type} [Fintype I] (p t : I → ℝ),(∀ i,0≤p i ∧ 0≤t i) → (∑ i,p i)=1 →
        min (∑ i,p i*f (t i)) (∑ i,p i*f (m^2*t i))≤(exp (-1)+E)/2 := by
  intro f E; have pm := zero_lt_one.trans_le hm
  have dec : AntitoneOn f (Ici 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _) (by dsimp only [f]; fun_prop)
    · dsimp only [f]; fun_prop
    · intro x hx; rw [interior_Ici] at hx
      have d := (hasDerivAt_id x).mul (hasDerivAt_id x).neg.exp
      rw [show deriv f x=_ from d.deriv]; dsimp only [id_eq,Pi.neg_apply]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hx.le) (exp_pos (-x)).le]
  have cap x : f x≤exp (-1) := by
    dsimp only [f]
    have e := add_one_le_exp (x-1)
    have mul := mul_le_mul_of_nonneg_right e (exp_pos (-x)).le
    rw [←exp_add,show x-1+-x= -1 by ring] at mul; linarith only [mul]
  have bound t (pt : 0≤t) : min (f t) (f (m^2*t))≤E ∧ f t+f (m^2*t)≤exp (-1)+E := by
    rcases le_or_gt t (1/m) with h|h
    · have l : f t≤1/m := by
        dsimp only [f]
        have e := mul_le_mul_of_nonneg_left (exp_le_one_iff.mpr (neg_nonpos.mpr pt)) pt
        linarith only [e,h]
      have a := l.trans (le_max_left _ (f m))
      exact ⟨(min_le_left ..).trans a,by linarith only [a,cap (m^2*t)]⟩
    · have lt : m≤m^2*t := by
        have e := (div_lt_iff₀ pm).mp h; nlinarith only [mul_lt_mul_of_pos_left e pm]
      have a := (dec hm (hm.trans lt) lt).trans (le_max_right (1/m) _)
      exact ⟨(min_le_right ..).trans a,by linarith only [a,cap t]⟩
  refine ⟨fun t h => (bound t h).1,?_,?_⟩
  · apply le_min <;> dsimp only [f] <;> simp only [one_mul] <;> first
      | linarith only [mul_nonneg (show 0≤1/m^2 by positivity) (exp_pos (-(1/m^2))).le]
      | linarith only [mul_nonneg (sq_nonneg m) (exp_pos (-(m^2))).le]
  · intro I _ p t h unit; let a := ∑ i,p i*f (t i); let b := ∑ i,p i*f (m^2*t i)
    have total : a+b≤exp (-1)+E := by
      dsimp only [a,b]
      rw [←sum_add_distrib,show exp (-1)+E=(∑ i,p i)*(exp (-1)+E) by rw [unit,one_mul],
        Finset.sum_mul]
      exact sum_le_sum fun i _ => by
        rw [←mul_add]; exact mul_le_mul_of_nonneg_left (bound _ (h i).2).2 (h i).1
    change min a b≤_; linarith only [min_le_left a b,min_le_right a b,total]

end MathlibExt.Probability

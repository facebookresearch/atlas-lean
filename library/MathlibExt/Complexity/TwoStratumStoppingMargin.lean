/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Set Filter Topology

private theorem ratioRise (a b : ℝ) (pa : 0 < a) (ab : a < b) :
    StrictMonoOn (fun t : ℝ => cosh (b*t)/cosh (a*t)) (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi _)
  · exact ((continuous_cosh.comp (continuous_const.mul continuous_id)).div
      (continuous_cosh.comp (continuous_const.mul continuous_id))
      (fun _ => (cosh_pos _).ne')).continuousOn
  intro t ht; rw [isOpen_Ioi.interior_eq] at ht
  have dt (x : ℝ) : HasDerivAt (fun t => cosh (x*t)) (sinh (x*t)*x) t := by
    simpa [Function.comp_def] using (hasDerivAt_cosh (x*t)).comp t ((hasDerivAt_id t).const_mul x)
  have h := ((dt b).div (dt a) (cosh_pos _).ne').deriv
  change 0<deriv ((fun t => cosh (b*t))/(fun t => cosh (a*t))) t; rw [h]
  apply div_pos _ (sq_pos_of_pos (cosh_pos _))
  have bt := mul_lt_mul_of_pos_right ab ht
  have sub := sinh_pos_iff.mpr (sub_pos.mpr bt); rw [sinh_sub] at sub
  nlinarith only [mul_pos pa sub,mul_pos (sub_pos.mpr ab)
    (mul_pos (sinh_pos_iff.mpr (mul_pos (pa.trans ab) ht)) (cosh_pos (a*t)))]

-- Interpretation (not part of the statement). An i.i.d. $\pm1$ score walk stops on its first
-- lead of magnitude $k=m+2$. Two strata have odds $e^{2a}$ and $e^{2b}$ of an upper rather than
-- lower finish; at any admissible duration these are the same finish odds, since reflecting an
-- upper-finish path swaps every win and loss, leaving $k$ fewer wins in total and reducing the
-- net score by $2k$. So the single-step half-log odds are $a/k$ and $b/k$, and one extra win/loss
-- pair contributes
-- $p(1-p)=1/(4\cosh^2 t)$ at half-log odds $t$. The cross ratio of upper finishes in successive
-- duration bins between the two strata is then $R(m)$, with path counts, stratum sizes and the
-- starting duration cancelling; no declaration here proves this link.

/-- **A squared ratio of hyperbolic cosines strictly decreases, with excess of order $1/k^2$.**
Let $0<a<b$ be reals. For each natural number $m$ set $k=m+2$ and
$R(m)=\big(\cosh(b/k)/\cosh(a/k)\big)^2$, and for real $t$ set
$\mathrm{win}(t)=e^t/(2\cosh t)$ and $\mathrm{lose}(t)=e^{-t}/(2\cosh t)$. Then for every $m$,
$\mathrm{win}(a/k)\,\mathrm{lose}(a/k)\,/\,\big(\mathrm{win}(b/k)\,\mathrm{lose}(b/k)\big)=R(m)$;
$R$ is strictly decreasing in $m$; and $k^2(R(m)-1)$ tends to $b^2-a^2$ as $m\to\infty$.

Source: derived here. -/
theorem two_stratum_stopping_margin (a b : ℝ) (pa : 0 < a) (ab : a < b) :
    let k := fun m : ℕ => (m:ℝ)+2; let u := fun m => 1/k m
    let R := fun m => (cosh (b*u m)/cosh (a*u m))^2
    let win := fun t : ℝ => exp t/(2*cosh t); let lose := fun t : ℝ => exp (-t)/(2*cosh t)
    (∀ m,(win (a*u m)*lose (a*u m))/(win (b*u m)*lose (b*u m))=R m) ∧
      StrictAnti R ∧ Tendsto (fun m => (k m)^2*(R m-1)) atTop (𝓝 (b^2-a^2)) := by
  intro k u R win lose
  have pk m : 0<k m := by dsimp only [k]; positivity
  have pu m : 0<u m := one_div_pos.mpr (pk m)
  have shrink : Tendsto u atTop (𝓝 0) := by
    have t := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).comp (tendsto_add_atTop_nat 1)
    simpa [Function.comp_def,u,k,Nat.cast_add,add_assoc,show (1:ℝ)+1=2 by norm_num] using t
  have unc : Tendsto u atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨shrink,Eventually.of_forall (fun m => (pu m).ne')⟩
  have slope (z : ℝ) : Tendsto (fun m => k m*sinh (z*u m)) atTop (𝓝 z) := by
    have h : HasDerivAt (fun t : ℝ => sinh (z*t)) z 0 := by
      simpa [Function.comp_def] using (hasDerivAt_sinh (z*0)).comp 0
        ((hasDerivAt_id (0:ℝ)).const_mul z)
    simpa [Function.comp_def,smul_eq_mul,u] using h.tendsto_slope_zero.comp unc
  have ct : Tendsto (fun m => cosh (a*u m)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (continuous_cosh.tendsto (a*0)).comp
      ((tendsto_const_nhds (x:=a)).mul shrink)
  refine ⟨?_,?_,?_⟩
  · intro m; have pair t : win t*lose t=1/(4*cosh t^2) := by
      dsimp only [win,lose]; field_simp [(cosh_pos t).ne']; rw [←exp_add]; norm_num
    rw [pair,pair]; dsimp only [R]; field_simp [(cosh_pos _).ne']
  · intro m n lt; have s : u n<u m := one_div_lt_one_div_of_lt (pk _)
      (by dsimp [k]; exact_mod_cast Nat.add_lt_add_right lt 2)
    exact pow_lt_pow_left₀ (ratioRise a b pa ab (pu n) (pu m) s)
      (div_nonneg (cosh_pos _).le (cosh_pos _).le) (by decide)
  · have eq m : (k m)^2*(R m-1)=((k m*sinh (b*u m))^2-(k m*sinh (a*u m))^2)/(cosh (a*u m))^2 := by
      dsimp only [R]; rw [div_pow,eq_div_iff (pow_ne_zero 2 (cosh_pos _).ne')]
      field_simp [(cosh_pos (a*u m)).ne']; rw [cosh_sq,cosh_sq]; ring
    have t := (((slope b).pow 2).sub ((slope a).pow 2)).div (ct.pow 2) (by norm_num)
    simp_rw [eq]; simpa [Pi.div_def] using t

end MathlibExt.Probability

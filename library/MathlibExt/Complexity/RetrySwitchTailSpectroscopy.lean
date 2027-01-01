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
open Filter Topology Set

/-- **Subleading restart switch prices expose retry types hidden in the leading prices.**
Episodes are independent. Each costs the setup fee and selects the failure retention $a$ (fast)
with probability $w$, otherwise $b$ (slow), where $0<w<1$ and $0<a<b<1$. Conditional on the type,
unit-cost attempts fail independently with that probability; restart after $n\ge1$ failures and
compare the expected total cost to first success. Look only at the setup prices where consecutive
cutoffs tie, far out on the cutoff axis. In the regime $a<b^2$, their limiting price and first
deficit ratio identify neither type. The second decay ratio exposes the slow retention itself and
recovers the fast retention and the type mass. Two explicit models even agree in their limit,
first ratio *and* leading amplitude. No completion-time sample is used in the inverse.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, gives the product law for the repeated failures
conditional on a type. The recovery from tail switch prices is proved here. -/
theorem retry_switch_tail_spectroscopy (a b w : ℝ) (pa : 0 < a) (ab : a < b) (one : b < 1)
    (slow : a < b ^ 2) (mix : w ∈ Ioo (0 : ℝ) 1) :
    let S := fun n : ℕ => w*a^n+(1-w)*b^n
    let A := fun n : ℕ => w*(1-a^n)/(1-a)+(1-w)*(1-b^n)/(1-b)
    let fee := fun n : ℕ => (1-S n)*S n/(S n-S (n+1))-A n
    let C := w*(b-a)/((1-b)*(1-a)); let r := a/b
    let L := w*(b-a)/((1-w)*(1-b)^2)
    let d := fun n => C-fee n; let v := fun n => L-d n/r^n
    Tendsto fee atTop (𝓝 C) ∧ Tendsto (fun n => d (n+1)/d n) atTop (𝓝 r) ∧
      Tendsto (fun n => d n/r^n) atTop (𝓝 L) ∧ Tendsto (fun n => v (n+1)/v n) atTop (𝓝 b) ∧
        r*b=a ∧ C*(1-a)*(1-b)/(b-a)=w := by
  intro S A fee C r L d v; have pb := pa.trans ab; have sa := sub_pos.mpr (ab.trans one)
  have sb := sub_pos.mpr one; have pw := mix.1; have qw := sub_pos.mpr mix.2
  let H := (1-w)*(b-a)/(1-a); let K := w*(1-a)/((1-w)*(1-b))
  have hH : 0<H := div_pos (mul_pos qw (sub_pos.mpr ab)) sa
  have hK : 0<K := div_pos (mul_pos pw sa) (mul_pos qw sb)
  have hL : 0<L := div_pos (mul_pos pw (sub_pos.mpr ab)) (mul_pos qw (sq_pos_of_pos sb))
  have rr : 0<r := div_pos pa pb; have rb : r<b := (div_lt_iff₀ pb).mpr (by nlinarith only [slow])
  have norm n : d n/r^n=L*(1-H*b^n)/(1+K*r^n) := by
    have den : 0<w*a^n*(1-a)+(1-w)*b^n*(1-b) := by positivity
    have f : S n-S (n+1)=w*a^n*(1-a)+(1-w)*b^n*(1-b) := by
      dsimp only [S]; rw [pow_succ,pow_succ]; ring
    have other : 0<1+K*r^n := by positivity
    dsimp only [d,fee]; rw [f]; dsimp only [C,A,S,L,H,K,r] at other ⊢
    rw [div_pow] at other ⊢; field_simp [den.ne',other.ne',pa.ne',pb.ne',qw.ne',sb.ne',sa.ne']; ring
  have zeroR := tendsto_pow_atTop_nhds_zero_of_lt_one rr.le (rb.trans one)
  have zeroB := tendsto_pow_atTop_nhds_zero_of_lt_one pb.le one
  have z : Tendsto (fun n => d n/r^n) atTop (𝓝 L) := by
    simp_rw [norm]; convert (tendsto_const_nhds.mul (tendsto_const_nhds.sub
      (tendsto_const_nhds.mul zeroB))).div (tendsto_const_nhds.add (tendsto_const_nhds.mul zeroR))
      (by norm_num : (1:ℝ)+K*0≠0) using 1; ring
  have correct n : v n/b^n=L*(H+K*(r/b)^n)/(1+K*r^n) := by
    have den : 0<1+K*r^n := by positivity
    dsimp only [v]; rw [norm,div_pow r b n]; field_simp [den.ne',pb.ne']; ring
  have small := tendsto_pow_atTop_nhds_zero_of_lt_one (div_pos rr pb).le ((div_lt_one pb).mpr rb)
  have vlim : Tendsto (fun n => v n/b^n) atTop (𝓝 (L*H)) := by
    simp_rw [correct]; convert (tendsto_const_nhds.mul (tendsto_const_nhds.add
      (tendsto_const_nhds.mul small))).div (tendsto_const_nhds.add (tendsto_const_nhds.mul zeroR))
      (by norm_num : (1:ℝ)+K*0≠0) using 1; ring
  have ratio (f : ℕ → ℝ) (p h : ℝ) (pp : 0<p) (ph : 0<h)
      (asym : Tendsto (fun n => f n/p^n) atTop (𝓝 h)) :
      Tendsto (fun n => f (n+1)/f n) atTop (𝓝 p) := by
    have shift := asym.comp (tendsto_add_atTop_nat 1)
    have lim := (shift.div asym ph.ne').mul (tendsto_const_nhds (x := p))
    rw [div_self ph.ne',one_mul] at lim
    apply lim.congr'; filter_upwards [asym.eventually_ne ph.ne'] with n hn
    change (f (n+1)/p^(n+1))/(f n/p^n)*p=_; rw [pow_succ]; field_simp
  have dlim : Tendsto d atTop (𝓝 0) := by
    have m := z.mul zeroR; rw [mul_zero] at m
    exact m.congr (fun n => div_mul_cancel₀ _ (pow_pos rr n).ne')
  have price : Tendsto fee atTop (𝓝 C) := by
    simpa only [sub_zero,d,sub_sub_cancel] using (tendsto_const_nhds (x := C)).sub dlim
  refine ⟨price,ratio _ _ _ rr hL z,z,ratio _ _ _ pb (mul_pos hL hH) vlim,?_,?_⟩
  · exact div_mul_cancel₀ _ pb.ne'
  · dsimp only [C]; field_simp [(sub_pos.mpr ab).ne',sa.ne',sb.ne']

end MathlibExt.Probability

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
open Real Filter Topology Set

/-- **A stronger adverse reader reverses only sufficiently extreme majorities in long panels.**
Assume $t>1$, equal prior odds on the two true signs and symmetric error loss.
One latent type is chosen for the whole panel independently of the true sign.
Given the truth and type, votes are independent, with odds of correctness $t^2$
for the good type and $t^{-4}$ for the adverse type. Along odd feasible panel rays, repeat the
size and the positive margin by the same factor. At a subcritical margin the Bayes
decision eventually follows the votes and at a supercritical one it reverses them,
regardless of the nondegenerate prior on types. At exact criticality it follows the
votes only if the good type is more probable. Tied prior weights favor reversal there.
Every rational margin fraction $0<k/l<1$ admits the algebraic critical equality
for suitable odds, but an odd panel ray requires both $k$ and $l$ to be odd.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 2.1, p. 43, introduces majority. The size-dependent Bayes
decision boundary under a common hidden reader type is proved here. -/
theorem contrarian_panel_margin_phase (t w : ℝ) (ht : 1 < t) (hw : w ∈ Ioo (0 : ℝ) 1)
    (k l : ℕ) (pk : 0 < k) (pl : 0 < l) :
    let A := t+1/t; let B := t^2+1/t^2
    let U := t^k; let V := (B/A)^l
    let vote := fun n : ℕ => w*U^n/(A^l)^n+(1-w)/((U^n)^2*(B^l)^n)
    let anti := fun n : ℕ => w/(U^n*(A^l)^n)+(1-w)*(U^n)^2/(B^l)^n
    (∀ n>0,vote n>anti n ↔ (U/V)^n+(1/(U*V))^n<w/(1-w)) ∧
      (k<l → ∃ z : ℝ,1<z ∧ z^k=((z^2+1/z^2)/(z+1/z))^l) ∧
      ∀ᶠ n : ℕ in atTop,
        ((vote n>anti n ↔ U<V ∨ (U=V ∧ 1/2<w)) ∧
          (vote n<anti n ↔ V<U ∨ (U=V ∧ w≤1/2))) := by
  intro A B U V vote anti; have pt := zero_lt_one.trans ht
  have pa : 0<A := by dsimp only [A]; positivity
  have pb : 0<B := by dsimp only [B]; positivity
  have order : A<B := by
    dsimp only [A,B]; apply (mul_lt_mul_iff_left₀ (sq_pos_of_pos pt)).mp
    field_simp; nlinarith only [mul_pos (sub_pos.mpr ht) (sub_pos.mpr
      (show (1:ℝ)<t^3 from one_lt_pow₀ ht (by decide : (3:ℕ)≠0)))]
  have pu : 1<U := one_lt_pow₀ ht pk.ne'
  have pv : 1<V := one_lt_pow₀ ((one_lt_div pa).mpr order) pl.ne'
  have u0 := zero_lt_one.trans pu; have v0 := zero_lt_one.trans pv; have wp := sub_pos.mpr hw.2
  let J := fun n : ℕ => (U/V)^n+(1/(U*V))^n
  have compare n (hn : 0<n) : (vote n>anti n ↔ J n<w/(1-w)) ∧
      (vote n<anti n ↔ w/(1-w)<J n) := by
    let x := U^n; let a := (A^l)^n; let b := (B^l)^n
    have xp : 1<x := one_lt_pow₀ pu hn.ne'; have x0 := zero_lt_one.trans xp
    have ap : 0<a := pow_pos (pow_pos pa _) _; have bp : 0<b := pow_pos (pow_pos pb _) _
    have frac : J n=a/b*(x+1/x) := by
      dsimp only [J,V,a,b,x]; rw [div_pow,one_div_pow,mul_pow,div_pow,div_pow]; field_simp
    have gap : vote n-anti n=((x-1/x)/a)*(1-w)*(w/(1-w)-J n) := by
      rw [frac]; change w*x/a+(1-w)/(x^2*b)-(w/(x*a)+(1-w)*x^2/b)=_
      field_simp; ring
    have p : 0<(x-1/x)/a*(1-w) := by
      exact mul_pos (div_pos (sub_pos.mpr (((div_lt_one x0).mpr xp).trans xp)) ap) wp
    constructor
    · constructor
      · intro h; have pos := sub_pos.mpr h; rw [gap] at pos
        exact sub_pos.mp ((mul_pos_iff_of_pos_left p).mp pos)
      · intro h; apply sub_pos.mp; rw [gap]; exact mul_pos p (sub_pos.mpr h)
    · rw [←sub_neg,gap]; constructor
      · intro h; by_contra! le; exact h.not_ge (mul_nonneg p.le (sub_nonneg.mpr le))
      · exact fun h => mul_neg_of_pos_of_neg p (sub_neg.mpr h)
  refine ⟨fun n hn => (compare n hn).1,?_,?_⟩
  · intro kl
    let S := fun (m : ℕ) (x : ℝ) => ∑ j∈Finset.range m,x^j
    let F := fun x => S (4*l) x-S (3*l+k) x-S (l+k) x
    have cont : Continuous F := by dsimp only [F,S]; fun_prop
    have low : F 1<0 := by
      simp [F,S]; linarith only [(show (0:ℝ)<k by exact_mod_cast pk)]
    have high : 0<F 2 := by
      have top : (2:ℝ)^(3*l+k+1)≤2^(4*l) := pow_le_pow_right₀ (by norm_num) (by omega)
      have other : (2:ℝ)^(l+k)≤2^(3*l+k) := pow_le_pow_right₀ (by norm_num) (by omega)
      dsimp only [F,S]
      rw [geom_sum_eq (by norm_num),geom_sum_eq (by norm_num),geom_sum_eq (by norm_num)]
      norm_num only [Nat.reduceSub,sub_self,show (2:ℝ)-1=1 by norm_num,div_one]
      rw [pow_succ] at top; linarith only [top,other]
    obtain ⟨y,mem,root⟩ := intermediate_value_Icc (show (1:ℝ)≤2 by norm_num) cont.continuousOn
      (show (0:ℝ)∈Set.Icc (F 1) (F 2) from ⟨low.le,high.le⟩)
    have py : 1<y := lt_of_le_of_ne mem.1 (fun e => (low.ne (e ▸ root)))
    have zero := zero_lt_one.trans py
    let z := y^l; have pz := one_lt_pow₀ py pl.ne'
    have expand : y^(4*l)-y^(3*l+k)-y^(l+k)+1=0 := by
      have h := congrArg (·*(y-1)) root; dsimp only [F,S] at h
      simp only [sub_mul,geom_sum_mul,zero_mul] at h; linarith only [h]
    have p0 : 0<z := zero_lt_one.trans pz
    have rel : z^4+1=y^k*(z^3+z) := by
      rw [show 4*l=l*4 by omega,show 3*l+k=l*3+k by omega,
        pow_add,pow_add,pow_mul,pow_mul] at expand
      dsimp only [z]; linarith only [expand]
    have id : (z^2+1/z^2)/(z+1/z)=y^k := by
      have den : 0<z+1/z := by positivity
      have cross : (z^2+1/z^2)/(z+1/z)=(z^4+1)/(z^3+z) := by
        apply (div_eq_div_iff den.ne' (add_pos (pow_pos p0 _) p0).ne').mpr; field_simp
      rw [cross,div_eq_iff (add_pos (pow_pos p0 _) p0).ne']; exact rel
    refine ⟨z,pz,?_⟩; rw [id]; dsimp only [z]; rw [←pow_mul,←pow_mul,Nat.mul_comm]
  have small : 1/(U*V)<1 := (div_lt_one (mul_pos u0 v0)).mpr (one_lt_mul_of_le_of_lt pu.le pv)
  have tiny := tendsto_pow_atTop_nhds_zero_of_lt_one (one_div_nonneg.mpr (mul_pos u0 v0).le) small
  rcases lt_trichotomy U V with lo|eq|hi
  · have h := tendsto_pow_atTop_nhds_zero_of_lt_one
      (div_nonneg u0.le v0.le) ((div_lt_one v0).mpr lo)
    have z : Tendsto J atTop (𝓝 0) := by simpa [J] using h.add tiny
    filter_upwards [eventually_gt_atTop 0,z.eventually_lt_const (div_pos hw.1 wp)] with n hn lim
    have gt := (compare n hn).1.mpr lim; simp [gt,gt.not_gt,lo,lo.ne,lo.not_gt]
  · have pos n : 0<(1/(U*V))^n := pow_pos (by positivity) _
    have form n : J n=1+(1/(U*V))^n := by dsimp only [J]; rw [eq,div_self v0.ne',one_pow]
    have z : Tendsto J atTop (𝓝 1) := by
      have e : J=fun n => 1+(1/(U*V))^n := funext form
      rw [e]; simpa only [add_zero] using (tendsto_const_nhds (x := (1:ℝ))).add tiny
    by_cases good : 1/2<w
    · have greater : 1<w/(1-w) := (one_lt_div wp).mpr (by linarith only [good])
      filter_upwards [eventually_gt_atTop 0,z.eventually_lt_const greater] with n hn lim
      have gt := (compare n hn).1.mpr lim
      simp only [eq,lt_irrefl,false_or,true_and,gt,gt.not_gt,good,not_le.mpr good]
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have less : w/(1-w)<J n := by
        rw [form]; have h := (div_le_one wp).mpr (show w≤1-w by linarith only [le_of_not_gt good])
        linarith only [h,pos n]
      have lt := (compare n hn).2.mpr less
      simp only [eq,lt_irrefl,false_or,true_and,lt,lt.not_gt,good,le_of_not_gt good]
  · let F := fun n : ℕ => (U/V)^n
    have big : Tendsto F atTop atTop := tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div v0).mpr hi)
    filter_upwards [eventually_gt_atTop 0,big.eventually_gt_atTop (w/(1-w))] with n hn b
    have lt := (compare n hn).2.mpr (b.trans_le
      (le_add_of_nonneg_right (pow_pos (by positivity : 0<1/(U*V)) n).le))
    simp [lt,lt.not_gt,hi,hi.ne.symm,hi.not_gt]

end MathlibExt.Probability

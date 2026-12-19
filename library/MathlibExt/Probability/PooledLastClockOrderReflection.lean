/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-!
# Order reflection from a partially timed last-finisher menu lottery

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, Theorem 2.21, p. 22. Vadhan treats independent random observations. The censored late-last
readout and order reflection across untimed and timed clock menus are local.

Intended reading of `report` (not proved in this file): for independent exponential clocks of
positive rates $r_j$ on the labels of a menu $S$ and a time $d≥0$, the value at $i\in S$ is the
probability that label $i$ finishes last and after time $d$. At its own exponential quantile
$x=e^{-r_i t}$, a competitor $j$ has already finished with probability $1-x^{r_j/r_i}$, and
integrating the product of these through $e^{-r_i d}$ gives that probability. An absent label
contributes zero, so the same label histogram can pool overlapping menus.
-/

@[expose] public section

namespace MathlibExt.Probability.PooledLastClockOrderReflection
open Real MeasureTheory Finset

private noncomputable def tail {I : Type*} [DecidableEq I] (S : Finset I) (r : I → ℝ) (i : I)
    (x : ℝ) :=
  ∏ j∈S.erase i,(1-x^(r j/r i))

/-- **Raw last-finisher mass on one hidden clock menu after a minimum reporting time.**
For a finite set $S$ of labels, real numbers $r_j$ and $d$, and a label $i$: if $i\in S$,
then
$\mathrm{report}(S,r,d,i)=\int_0^{e^{-r_i d}}\prod_{j\in S\setminus\{i\}}(1-x^{r_j/r_i})\,dx$
(real powers, with $r_j/r_i=0$ when $r_i=0$). The integral is taken to be zero when the
integrand is not interval-integrable. For $i\notin S$ the report is zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, Theorem 2.21, p. 22. Vadhan treats independent observations. The censored last-finisher
instrument is defined here. -/
noncomputable def report {I : Type*} [DecidableEq I] (S : Finset I) (r : I → ℝ) (d : ℝ) (i : I) :=
  if i∈S then ∫ x in (0:ℝ)..exp (-(r i*d)), ∏ j∈S.erase i,(1-x^(r j/r i)) else 0

private theorem compare {I : Type*} [DecidableEq I] (S : Finset I) (i : I) (mem : i ∈ S)
    (r s : I → ℝ) (pr : ∀ j, 0 < r j) (ps : ∀ j, 0 < s j) (d : ℝ) (non : 0 ≤ d) (inc : r i < s i)
    (rat : ∀ j ∈ S, s j / s i ≤ r j / r i) :
    report S s d i≤report S r d i ∧
      (0<d ∨ (∃ j∈S,s j/s i<r j/r i) → report S s d i<report S r d i) := by
  classical
  let a := exp (-(s i*d)); let b := exp (-(r i*d))
  have ap : 0<a := exp_pos _; have bp : 0<b := exp_pos _
  have top : b≤1 := exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (pr i).le non))
  have ab : a≤b := exp_le_exp.mpr (by nlinarith only [mul_nonneg (sub_nonneg.mpr inc.le) non])
  have cont (v : I → ℝ) (pv : ∀ j,0<v j) : Continuous (tail S v i) :=
    continuous_finsetProd _ (fun j _ ↦ continuous_const.sub (continuous_rpow_const (div_pos (pv
        j) (pv i)).le))
  have less (x : ℝ) (hx : 0<x) (one : x<1) : 0<tail S r i x :=
    prod_pos (fun j _ ↦ sub_pos.mpr (rpow_lt_one hx.le one (div_pos (pr j) (pr i))))
  have cmp (x : ℝ) (hx : 0<x) (one : x≤1) : tail S s i x≤tail S r i x := by
    dsimp only [tail]; apply prod_le_prod₀ <;> intro j hj
    · exact sub_nonneg.mpr (rpow_le_one hx.le one (div_pos (ps j) (ps i)).le)
    · exact sub_le_sub_left (rpow_le_rpow_of_exponent_ge hx one (rat j (mem_erase.mp hj).2)) 1
  have pre := intervalIntegral.integral_mono_on_of_le_Ioo (μ:=volume) ap.le ((cont s
      ps).intervalIntegrable 0 a)
    ((cont r pr).intervalIntegrable 0 a) (fun x hx ↦ cmp x hx.1 (hx.2.le.trans (ab.trans top)))
  have addEq := intervalIntegral.integral_add_adjacent_intervals ((cont r
      pr).intervalIntegrable 0 a (μ:=volume)) ((cont r pr).intervalIntegrable a b)
  have tailnn : 0 ≤ (∫ x in a..b,tail S r i x) := intervalIntegral.integral_nonneg ab (fun x hx ↦
    prod_nonneg (fun j _ ↦ sub_nonneg.mpr (rpow_le_one (ap.le.trans hx.1) (hx.2.trans top)
        (div_pos (pr j) (pr i)).le)))
  simp only [report,mem,ite_true]; change (∫ x in (0:ℝ)..a,tail S s i x)≤_ ∧ _
  refine ⟨?_,?_⟩
  · change (∫ x in (0:ℝ)..a,tail S s i x) ≤ (∫ x in (0:ℝ)..b,tail S r i x)
    linarith only [pre,addEq,tailnn]
  intro reason; change (∫ x in (0:ℝ)..a,tail S s i x) < (∫ x in (0:ℝ)..b,tail S r i x)
  rcases reason with hd|⟨j,hj,small⟩
  · have strict : a<b := exp_lt_exp.mpr (by nlinarith only [mul_pos (sub_pos.mpr inc) hd])
    have gt := intervalIntegral.intervalIntegral_pos_of_pos_on ((cont r pr).intervalIntegrable
        a b (μ:=volume))
      (fun x hx ↦ less x (ap.trans hx.1) (hx.2.trans_le top)) strict
    linarith only [pre,addEq,gt]
  · let x := a/2; have xp : 0<x := by dsimp [x]; positivity
    have one : x<1 := by dsimp [x]; linarith
    have ne : j≠i := by intro e; subst j; simp [(pr i).ne',(ps i).ne'] at small
    have jmem : j∈S.erase i := mem_erase.mpr ⟨ne,hj⟩
    have strict : tail S s i x<tail S r i x := by
      dsimp only [tail]
      rw [←mul_prod_erase _ _ jmem,←mul_prod_erase _ (fun j ↦ 1-x^(r j/r i)) jmem]
      apply mul_lt_mul_of_lt_of_le_of_pos_of_nonneg
      · exact sub_lt_sub_left (rpow_lt_rpow_of_exponent_gt xp one small) 1
      · apply prod_le_prod₀ <;> intro z hz
        · exact sub_nonneg.mpr (rpow_le_one xp.le one.le (div_pos (ps z) (ps i)).le)
        · exact sub_le_sub_left (rpow_le_rpow_of_exponent_ge xp one.le (rat z (mem_erase.mp
            (mem_erase.mp hz).2).2)) 1
      · exact prod_pos (fun z _ ↦ sub_pos.mpr (rpow_lt_one xp.le one (div_pos (ps z) (ps i))))
      · exact sub_nonneg.mpr (rpow_le_one xp.le one.le (div_pos (pr j) (pr i)).le)
    have gt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt ap
      (cont s ps).continuousOn (cont r pr).continuousOn (fun z hz ↦ cmp z hz.1 (hz.2.trans
          (ab.trans top)))
      ⟨x,⟨xp.le,by dsimp [x]; linarith⟩,strict⟩
    linarith only [gt,addEq,tailnn]

/-- **Dominance of pooled late-last reports forces the reverse order of all clock rates.**
Let the label set $I$ be finite and the menu set $J$ finite. Each menu $j$ has a finite label
set $S_j$, a weight $w_j≥0$ and a reporting time $d_j≥0$; the weights need not sum to one.
Assume that every nonempty finite set $T$ of labels contains a label $i$ lying in some $S_j$
with $w_j>0$ such that $d_j>0$ or $S_j$ contains a label outside $T$. Let $r$ and $s$ be
positive rates on $I$. The pooled mass of label $i$ under rates $r$ is
$\sum_j w_j\,\mathrm{report}(S_j,r,d_j,i)$. If, for every label $i$, the pooled mass under $r$
is at most the pooled mass under $s$, then $s_i≤r_i$ for every label $i$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, Theorem 2.21, p. 22. Vadhan studies independent samples. Order reflection under censoring
and pooling across a partially timed menu system is proved here. -/
theorem reflectOrder {I J : Type*} [Finite I] [Fintype J] [DecidableEq I] (S : J → Finset I)
    (w d : J → ℝ) (non : ∀ j, 0 ≤ w j ∧ 0 ≤ d j)
    (anchor : ∀ T : Finset I,T.Nonempty → ∃ i∈T,∃ j,i∈S j ∧ 0<w j ∧ (0<d j ∨ ∃ k∈S j,k∉T))
    (r s : I → ℝ) (pr : ∀ i,0<r i) (ps : ∀ i,0<s i)
    (larger : ∀ i,(∑ j,w j*report (S j) r (d j) i)≤∑ j,w j*report (S j) s (d j) i) :
    ∀ i,s i≤r i := by
  classical
  let _ := Fintype.ofFinite I
  intro x; by_contra! bad; let q := fun i ↦ s i/r i
  obtain ⟨z,_,top⟩ := univ.exists_max_image q ⟨x,mem_univ _⟩
  let T := univ.filter (fun i ↦ q i=q z); have nz : T.Nonempty := ⟨z,by simp [T]⟩
  obtain ⟨i,hi,j,m,pw,hit⟩ := anchor T nz
  have best := (mem_filter.mp hi).2
  have inc : r i<s i := (one_lt_div (pr i)).1 (show 1<q i by
    rw [best]; exact ((one_lt_div (pr x)).2 bad).trans_le (top _ (mem_univ _)))
  have cmp (k) : s k/s i≤r k/r i := by
    apply (div_le_div_iff₀ (ps i) (pr i)).2
    exact (div_le_div_iff₀ (pr k) (pr i)).1 ((top k (mem_univ _)).trans_eq best.symm)
        |>.trans_eq (mul_comm ..)
  have le (l) : w l*report (S l) s (d l) i≤w l*report (S l) r (d l) i := by
    by_cases h : i∈S l
    · exact mul_le_mul_of_nonneg_left (compare _ _ h _ _ pr ps _ (non l).2 inc (fun k _ ↦ cmp
        k)).1 (non l).1
    · simp [report,h]
  have strict : report (S j) s (d j) i<report (S j) r (d j) i := by
    apply (compare _ _ m _ _ pr ps _ (non j).2 inc (fun k _ ↦ cmp k)).2
    rcases hit with timed|⟨k,mk,hk⟩
    · exact Or.inl timed
    · have n : q k≠q i := fun e ↦ hk (mem_filter.mpr ⟨mem_univ _,e.trans best⟩)
      have lt := lt_of_le_of_ne ((top k (mem_univ _)).trans_eq best.symm) n
      refine Or.inr ⟨k,mk,(div_lt_div_iff₀ (ps i) (pr i)).2 ?_⟩
      linarith only [(div_lt_div_iff₀ (pr k) (pr i)).1 lt]
  exact (sum_lt_sum (fun j _ ↦ le j) ⟨j,mem_univ _,mul_lt_mul_of_pos_left strict pw⟩).not_ge
      (larger i)

end MathlibExt.Probability.PooledLastClockOrderReflection

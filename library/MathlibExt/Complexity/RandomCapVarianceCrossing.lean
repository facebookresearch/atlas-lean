/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Set Finset

/-- **Moving a random one-item cap across independent detection reverses its variance effect.**
For a batch of $n=k+2$ identical items, each is detected independently with probability
$p$. With probability $r$ a cap of $n-1$ applies, independently of all detections; otherwise
there is no cap. Capping first removes one potential item. Capping after detection removes
one success only if all $n$ items were detected. For every $0<r\le1$ there is exactly one
interior detection probability at which the two reported count variances agree. Below it
capping after detection gives the larger variance; above it the inequality reverses.
Increasing the cap probability strictly increases this interior crossing. The comparison
is restricted to $0<p<1$, since the endpoints always tie. The regression counts the two
physical random experiments separately, without using their variance formulas.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, provides independent finite-coordinate sampling.
The single crossing of capped count variances and its dependence on cap frequency are derived
here. -/
theorem random_cap_variance_crossing (k : ℕ) :
    let n := k+2
    let before := fun r p : ℝ => (n-1:ℕ)*p*(1-p)+(1-r)*p*(1-(1-r)*p)
    let later := fun r p : ℝ => (n:ℝ)*p*(1-p)+r*p^n*(1-r*p^n)-2*n*(1-p)*r*p^n
    ∃ cut : ℝ → ℝ,(∀ r∈Ioc (0:ℝ) 1,cut r∈Ioo (0:ℝ) 1 ∧
      ∀ p∈Ioo (0:ℝ) 1,(later r p=before r p ↔ p=cut r) ∧
        (before r p<later r p ↔ p<cut r) ∧ (later r p<before r p ↔ cut r<p)) ∧
      StrictMonoOn cut (Ioc (0:ℝ) 1) := by
  classical
  intro n before later
  let m := k+1
  let A := fun p : ℝ => ∑ j∈range k,p^(j+1)
  let S := fun p : ℝ => ∑ j∈range n,p^j
  let H := fun r p : ℝ => (1-r)*A p+∑ j∈range n,p^m*(2-r*p^j)
  have expr r p : H r p=(1-r)*A p+p^m*(2*n-r*S p) := by
    dsimp only [H,S]; rw [←mul_sum,Finset.sum_sub_distrib,←Finset.mul_sum]
    simp only [sum_const,card_range,nsmul_eq_mul]; ring
  have diff r p : later r p-before r p=r*p*(1-p)*(1-H r p) := by
    have G := geom_sum_mul p n; have K := geom_sum_mul p k
    have E : A p=p*(∑ j∈range k,p^j) := by simp [A,mul_sum,pow_succ,mul_comm]
    rw [expr,E]; dsimp only [later,before,S,m,n] at *
    rw [show k+2-1=k+1 by omega]; simp only [Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] at *
    simp only [pow_add,pow_one,pow_two] at *
    linear_combination (r^2*p^k*p^2)*G-(r*(1-r)*p^2)*K
  have strict r (hr : r∈Ioc (0:ℝ) 1) : StrictMonoOn (H r) (Icc (0:ℝ) 1) := by
    intro x hx y hy xy
    have inc (j : ℕ) (hj : j≤m) : x^m*(2-r*x^j)≤y^m*(2-r*y^j) := by
      have h : 0≤2-r*(x^j+y^j) := by
        have X : x^j≤1 := pow_le_one₀ hx.1 hx.2; have Y : y^j≤1 := pow_le_one₀ hy.1 hy.2
        nlinarith only [mul_nonneg hr.1.le (show 0≤2-(x^j+y^j) by linarith only [X,Y]),hr.2]
      have cross : 0≤x^j*y^m-y^j*x^m := by
        rw [show m=j+(m-j) by omega,pow_add,pow_add]
        nlinarith only [mul_nonneg (mul_nonneg (pow_nonneg hx.1 j) (pow_nonneg hy.1 j))
          (sub_nonneg.mpr (pow_le_pow_left₀ hx.1 xy.le (m-j)))]
      nlinarith only [mul_nonneg h (sub_nonneg.mpr (pow_le_pow_left₀ hx.1 xy.le m)),
        mul_nonneg hr.1.le cross]
    have inc0 : x^m*(2-r*x^0)<y^m*(2-r*y^0) := by
      simp only [pow_zero,mul_one]; exact mul_lt_mul_of_pos_right
        (pow_lt_pow_left₀ xy hx.1 (by dsimp only [m]; omega)) (by linarith only [hr.2])
    have L : A x≤A y := sum_le_sum fun j _ => pow_le_pow_left₀ hx.1 xy.le (j+1)
    apply add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left L (sub_nonneg.mpr hr.2))
    apply sum_lt_sum (fun i hi => inc i (by have := mem_range.mp hi; dsimp only [m,n] at *; omega))
    exact ⟨0,by simp [n],inc0⟩
  have cut r (hr : r∈Ioc (0:ℝ) 1) : ∃ x∈Ioo (0:ℝ) 1,H r x=1 := by
    have zero : H r 0=0 := by simp [H,A,m,zero_pow]
    have one : 1<H r 1 := by
      rw [expr]; simp only [S,A,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one,one_mul]
      have hn : (2:ℝ)≤n := by dsimp only [n]; exact_mod_cast (show 2≤k+2 by omega)
      nlinarith only [mul_nonneg (sub_nonneg.mpr hr.2) (show 0≤(k:ℝ) by positivity),
        mul_nonneg (sub_nonneg.mpr hr.2) (show 0≤(n:ℝ) by positivity),hn]
    have cont : Continuous (H r) := by dsimp only [H,A]; fun_prop
    obtain ⟨x,hx,e⟩ := intermediate_value_Icc (by norm_num : (0:ℝ)≤1) cont.continuousOn
      (show (1:ℝ)∈Icc (H r 0) (H r 1) by rw [zero]; exact ⟨zero_le_one,one.le⟩)
    refine ⟨x,⟨lt_of_le_of_ne hx.1 ?_,lt_of_le_of_ne hx.2 ?_⟩,e⟩
    · rintro rfl; linarith only [zero,e]
    · rintro rfl; linarith only [one,e]
  let C := fun r => if h : r∈Ioc (0:ℝ) 1 then (cut r h).choose else 0
  have spec r (h : r∈Ioc (0:ℝ) 1) : C r∈Ioo (0:ℝ) 1 ∧ H r (C r)=1 := by
    simpa only [C,dite_eq_left h] using (cut r h).choose_spec
  refine ⟨C,?_,?_⟩
  · intro r hr; obtain ⟨hc,e⟩ := spec r hr; refine ⟨hc,?_⟩; intro p hp
    have pos := mul_pos (mul_pos hr.1 hp.1) (sub_pos.mpr hp.2)
    have M := strict r hr; have eq := diff r p
    have hp' : p∈Icc (0:ℝ) 1 := ⟨hp.1.le,hp.2.le⟩; have hc' : C r∈Icc (0:ℝ) 1 := ⟨hc.1.le,hc.2.le⟩
    rcases lt_trichotomy p (C r) with l|l|l
    · have z := M hp' hc' l; rw [e] at z
      have lt : before r p<later r p := by linarith only [mul_pos pos (sub_pos.mpr z),eq]
      simp [l,l.ne,l.not_gt,lt,lt.ne',lt.not_gt]
    · subst p; rw [e,sub_self,mul_zero] at eq; simp [sub_eq_zero.mp eq]
    · have z := M hc' hp' l; rw [e] at z
      have lt : later r p<before r p := by
        linarith only [mul_neg_of_pos_of_neg pos (sub_neg.mpr z),eq]
      simp [l,l.ne',l.not_gt,lt,lt.ne,lt.not_gt]
  · intro r hr s hs rs; obtain ⟨hc,e⟩ := spec r hr; obtain ⟨hd,f⟩ := spec s hs
    have down : H s (C r)<H r (C r) := by
      rw [expr,expr]; have pa : 0≤A (C r) := sum_nonneg fun _ _ => pow_nonneg hc.1.le _
      have ps : 0<S (C r) := sum_pos (fun _ _ => pow_pos hc.1 _) (by simp [n])
      nlinarith only [mul_nonneg (sub_pos.mpr rs).le pa,
        mul_pos (mul_pos (pow_pos hc.1 m) (sub_pos.mpr rs)) ps]
    by_contra! le
    have op := (strict s hs).monotoneOn (show C s∈Icc (0:ℝ) 1 from ⟨hd.1.le,hd.2.le⟩)
      (show C r∈Icc (0:ℝ) 1 from ⟨hc.1.le,hc.2.le⟩) le
    linarith only [op,down,e,f]

end MathlibExt.Probability

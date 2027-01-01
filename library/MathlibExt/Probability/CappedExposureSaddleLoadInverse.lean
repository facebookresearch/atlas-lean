/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Inferring oracle loads from an interior balanced design

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan estimates a bounded oracle average. The hidden
loads here enter an inverse-effort second moment against an adversary with capped fractional
exposure.
-/

@[expose] public section
namespace MathlibExt.Probability.CappedExposureSaddleLoadInverse
open Finset

/-- **Exposure consumed by a capped proportional allocation at a given level.**
At level $k>0$ give stratum $i$ its measured effort share divided by $k$,
or one if that ratio exceeds one. Add across the finite roster. Effort shares
are strictly positive and normalized for the inverse problem below.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan estimates an average by querying an oracle. The
capped fractional exposure budget belongs to the inverse design here. -/
noncomputable def demand {I : Type*} [Fintype I] (p : I → ℝ) (k : ℝ) :=
  ∑ i,min 1 (p i/k)

private theorem cutoff {I : Type*} [Fintype I] (o : I) (p : I → ℝ)
    (pos : ∀ i, 0 < p i) (one : (∑ i, p i) = 1) (B : ℝ) (budget : 0 < B ∧ B < Fintype.card I) :
    ∃! k : ℝ,0<k ∧ demand p k=B := by
  classical
  let S := univ.image p; have ne : S.Nonempty := ⟨p o,mem_image.mpr ⟨o,mem_univ _,rfl⟩⟩
  let l := S.min' ne; obtain ⟨j,_,ej⟩ := mem_image.mp (S.min'_mem ne)
  have pl : 0<l := by change 0<S.min' ne; simpa only [←ej] using pos j
  have lo i : l≤p i := min'_le _ _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
  let h := l+2/B; have lt : l<h := lt_add_of_pos_right _ (div_pos (by norm_num) budget.1)
  have low : B≤demand p l := by
    have m i : min 1 (p i/l)=1 := min_eq_left ((one_le_div pl).mpr (lo i))
    simpa [demand,m] using budget.2.le
  have upper : demand p h≤B := by
    apply (sum_le_sum (s:=(univ:Finset I)) (fun i _ ↦ min_le_right (1:ℝ) (p i/h))).trans
    rw [←sum_div,one]; apply (div_le_iff₀ (pl.trans lt)).mpr
    dsimp [h]
    have id := div_mul_cancel₀ (2:ℝ) budget.1.ne'
    nlinarith only [id,mul_pos pl budget.1]
  have cont : ContinuousOn (demand p) (Set.Icc l h) := by
    intro u hu
    apply ContinuousAt.continuousWithinAt
    unfold demand
    fun_prop (disch := exact (pl.trans_le hu.1).ne')
  obtain ⟨k,hk,e⟩ := intermediate_value_Icc' lt.le cont (show B∈Set.Icc (demand p h) (demand p
      l) from ⟨upper,low⟩)
  have sep (u v : ℝ) (pu : 0<u) (uv : u<v) (ev : demand p v=B) : demand p v<demand p u := by
    have sm : ∃ i,p i<v := by
      by_contra! all
      have m i : min 1 (p i/v)=1 := min_eq_left ((one_le_div (pu.trans uv)).mpr (all i))
      simp [demand,m] at ev; linarith only [ev,budget.2]
    obtain ⟨i,hi⟩ := sm; have each j := div_lt_div_of_pos_left (pos j) pu uv
    apply sum_lt_sum (fun j _ ↦ min_le_min_left _ (each j).le); refine ⟨i,mem_univ _,?_⟩
    have left := (div_lt_one (pu.trans uv)).mpr hi
    rw [min_eq_right left.le]
    exact lt_min left (each i)
  have pk := pl.trans_le hk.1; refine ⟨k,⟨pk,e⟩,?_⟩
  rintro v ⟨pv,ev⟩; rcases lt_trichotomy v k with lt|same|lt
  · linarith only [sep v k pv lt e,ev,e]
  · exact same
  · linarith only [sep k v pk lt ev,ev,e]

/-- **Interior effort prices and exposure exchanges identify all compatible load ratios.**
On a finite nonempty roster let positive observed effort shares sum to one.
The adversary distributes nonnegative exposures at most one with prescribed
total $B$ strictly between zero and the roster size. At a balanced design
all marginal effort prices $d_i a_i^2/p_i^2$ agree at a positive value.
Moving exposure from any positive coordinate to any unsaturated one must
not improve the linear exposure bill. For positive loads and for exposures in
the closed unit interval, these conditions including the total budget hold
exactly for one exposure vector and one load ray: at the unique level $k$
consuming $B$, exposure is $\min(1,p_i/k)$, while squared loads are one
common positive multiple of $\max(p_i^2,kp_i)$. No absolute load scale
is identifiable from the share and budget readings.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan studies estimation of a bounded oracle average.
The inverse-effort bill, its balanced marginal prices and the exposure exchanges describe a
separate finite design. -/
theorem recover {I : Type*} [Fintype I] (o : I) (p : I → ℝ) (pos : ∀ i, 0 < p i)
    (one : (∑ i, p i) = 1) (B : ℝ) (budget : 0 < B ∧ B < Fintype.card I) :
    ∃ k>0,demand p k=B ∧ (∀ t>0,demand p t=B → t=k) ∧
    ∀ a d : I → ℝ,(∀ i,0<a i ∧ d i∈Set.Icc (0:ℝ) 1) →
      (((∑ i,d i)=B ∧ (∃ L>0,∀ i,d i*(a i)^2=L*(p i)^2) ∧
        ∀ i j,0<d i → d j<1 → (a j)^2*p i≤(a i)^2*p j) ↔
      (∀ i,d i=min 1 (p i/k)) ∧ ∃ L>0,∀ i,(a i)^2=L*max ((p i)^2) (k*p i)) := by
  classical
  obtain ⟨k,⟨pk,dk⟩,uk⟩ := cutoff o p pos one B budget
  refine ⟨k,pk,dk,fun t pt e ↦ uk t ⟨pt,e⟩,?_⟩; intro a d hd
  have bridge (i) : min 1 (p i/k)*max ((p i)^2) (k*p i)=(p i)^2 := by
    rcases le_total k (p i) with le|le
    · have m : k*p i≤(p i)^2 := by nlinarith only [mul_le_mul_of_nonneg_right le (pos i).le]
      rw [min_eq_left ((one_le_div pk).mpr le),max_eq_left m,one_mul]
    · have m : (p i)^2≤k*p i := by nlinarith only [mul_le_mul_of_nonneg_right le (pos i).le]
      rw [min_eq_right ((div_le_one pk).mpr le),max_eq_right m]; field_simp
  constructor
  · rintro ⟨sum,⟨L,pL,price⟩,transfer⟩
    have live i : 0<d i := by
      have h := price i
      exact pos_of_mul_pos_left (h ▸ mul_pos pL (sq_pos_of_pos (pos i))) (sq_nonneg _)
    have sm : ∃ j,d j<1 := by
      by_contra! all
      have e i := le_antisymm (hd i).2.2 (all i)
      simp [e] at sum
      linarith only [sum,budget.2]
    obtain ⟨j,sj⟩ := sm; let t := p j/d j; have pt : 0<t := div_pos (pos j) (live j)
    have cmp (v w : I) (small : d w<1) : p w*d v≤p v*d w := by
      have h := mul_le_mul_of_nonneg_right (transfer v w (live v) small) (mul_pos (live v)
          (live w)).le
      apply (mul_le_mul_iff_right₀ (mul_pos (mul_pos pL (pos v)) (pos w))).mp
      calc _ = ((a w)^2*p v)*(d v*d w) := by linear_combination -(p v*d v)*(price w)
           _ ≤ ((a v)^2*p w)*(d v*d w) := h
           _ = _ := by linear_combination (p w*d w)*(price v)
    have dd i : d i=min 1 (p i/t) := by
      have h := cmp i j sj
      have lower : d i≤p i/t := by
        apply (le_div_iff₀ pt).mpr
        dsimp only [t]
        rw [←mul_div_assoc]
        apply (div_le_iff₀ (live j)).mpr
        linarith only [h]
      by_cases s : d i<1
      · have rev := cmp j i s
        have e : p i/t≤d i := by
          apply (div_le_iff₀ pt).mpr
          dsimp only [t]
          rw [←mul_div_assoc]
          apply (le_div_iff₀ (live j)).mpr
          linarith only [rev]
        rw [le_antisymm e lower,min_eq_right s.le]
      · have e := le_antisymm (hd i).2.2 (le_of_not_gt s); rw [e,min_eq_left (e ▸ lower)]
    have tk := uk t ⟨pt,by simpa only [demand,←dd] using sum⟩
    have eqk i : d i=min 1 (p i/k) := tk ▸ dd i
    refine ⟨eqk,L,pL,?_⟩; intro i; apply mul_left_cancel₀ (live i).ne'
    have b := bridge i; rw [←eqk i] at b; linear_combination price i-L*b
  · rintro ⟨dd,⟨L,pL,amp⟩⟩; refine ⟨by simpa only [dd,demand] using dk,⟨L,pL,?_⟩,?_⟩
    · intro i; rw [dd,amp]; linear_combination L*bridge i
    · intro i j _ small; have weak : p j/k<1 := by simpa [dd,min_lt_iff] using small
      have le := (div_lt_one pk).mp weak
      have left : (p j)^2≤k*p j := by
        nlinarith only [mul_le_mul_of_nonneg_right le.le (pos j).le]
      rw [amp,amp,max_eq_right left]; have h := le_max_right ((p i)^2) (k*p i)
      nlinarith only [mul_le_mul_of_nonneg_left h (mul_pos pL (pos j)).le]

end MathlibExt.Probability.CappedExposureSaddleLoadInverse

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

private def shell (p q : ℕ → ℝ) (t : ℝ) (j : ℕ) := ∑ i ∈ range (j+1),p i*q (j-i)*t^i

private theorem twoShell (p q P Q : ℕ → ℝ) (t u : ℝ) (m : ℕ) (pt : 0 < t) (tu : t < u)
    (zeros : p 0 = 1 ∧ q 0 = 1 ∧ P 0 = 1 ∧ Q 0 = 1) :
    (∀ j≤m,shell p q t j=shell P Q t j ∧ shell p q u j=shell P Q u j) ↔
      ∀ i≤m,p i=P i ∧ q i=Q i := by
  constructor
  · intro obs i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hi; cases i with
      | zero => exact ⟨zeros.1.trans zeros.2.2.1.symm,zeros.2.1.trans zeros.2.2.2.symm⟩
      | succ j =>
        have cut z (e : shell p q z (j+1)=shell P Q z (j+1)) :
            q (j+1)+p (j+1)*z^(j+1)=Q (j+1)+P (j+1)*z^(j+1) := by
          dsimp only [shell] at e; rw [sum_range_succ,
            sum_range_succ (f:=fun i => P i*Q (j+1-i)*z^i),
            sum_range_succ',sum_range_succ' (f:=fun i => P i*Q (j+1-i)*z^i)] at e
          have z0 := sum_congr (s₁:=range j) rfl fun k hk =>
            show p (k+1)*q (j+1-(k+1))*z^(k+1)=P (k+1)*Q (j+1-(k+1))*z^(k+1) by
              have kh := mem_range.mp hk
              rw [(ih _ (by omega : k+1<j+1) (by omega)).1,
                (ih _ (by omega : j+1-(k+1)<j+1) (by omega)).2]
          rw [z0] at e; simp only [Nat.sub_self,Nat.sub_zero,zeros.1,zeros.2.1,zeros.2.2.1,
            zeros.2.2.2,one_mul,mul_one,pow_zero] at e; linarith only [e]
        have l := cut t (obs (j+1) hi).1; have h := cut u (obs (j+1) hi).2
        have diff : t^(j+1)<u^(j+1) := pow_lt_pow_left₀ tu pt.le (Nat.succ_ne_zero j)
        have a : p (j+1)=P (j+1) := by
          apply mul_right_cancel₀ (sub_pos.mpr diff).ne'; linear_combination h-l
        exact ⟨a,by rw [a] at l; linarith only [l]⟩
  · intro eq j hj; constructor <;> apply sum_congr rfl <;> intro i hi <;>
      have le := mem_range.mp hi <;> rw [(eq i (by omega)).1,(eq (j-i) (by omega)).2]

/-- **Two tilted winning-margin tails link the endpoints only when their recovered ranges meet.**
Take independent scores on the integer levels zero through $n$, $n\ge2$, with the same
strictly positive reference weights. In each arm tilt one draw by $t^i$ at level $i$,
using two known positive tilts $t<u$. Keep only absolute winning margins from $n-k$ to
$n$, $0\le k<n$, losing all ties, directions and the retained fraction. Relative to the last
bin, cancel the known tilt factor $(1+t^{n-j})/(1+t^n)$ at margin $n-j$. In both arms
the corrected profiles agree exactly when the first $k+1$ weights match up to one factor
and the last $k+1$ up to another. When $n\le2k$ these factors must agree, identifying every
weight up to common scale. When $2k<n$ a separate rescaling of the entire low end by two
preserves every retained bin ratio but is not a common rescaling. No normalization is
required; unit-sum laws therefore have no scale ambiguity in the first regime.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, describes independent sampling on finite
coordinates. The two-tilt margin tail threshold is derived here. -/
theorem tilted_margin_tail_overlap (n k : ℕ) (size : 2 ≤ n) (cut : k < n) (t u : ℝ)
    (pt : 0 < t) (tu : t < u) (p q : ℕ → ℝ) (pos : ∀ i ≤ n, 0 < p i ∧ 0 < q i) :
    let low := fun (p : ℕ → ℝ) i => p i/p 0
    let high := fun (p : ℕ → ℝ) i => p (n-i)/p n
    let read := fun (p : ℕ → ℝ) (z : ℝ) j => ∑ i ∈ range (j+1),low p i*high p (j-i)*z^i
    let same := fun p q => ∀ j≤k,read p t j=read q t j ∧ read p u j=read q u j
    (same p q ↔ ∀ i≤k,low p i=low q i ∧ high p i=high q i) ∧
      (n≤2*k → (same p q ↔ ∃ s>0,∀ i≤n,q i=s*p i)) ∧
      (2*k<n → let Q := fun i => if i≤k then 2*p i else p i
        same p Q ∧ ¬∃ s : ℝ,∀ i≤n,Q i=s*p i) := by
  intro low high read same; have p0 := (pos 0 (Nat.zero_le _)).1; have pn := (pos n le_rfl).1
  have q0 := (pos 0 (Nat.zero_le _)).2; have qn := (pos n le_rfl).2
  have rule (P Q : ℕ → ℝ) (p0 : P 0≠0) (q0 : Q 0≠0) (pn : P n≠0) (qn : Q n≠0) :
      same P Q ↔ ∀ i≤k,low P i=low Q i ∧ high P i=high Q i := by
    apply twoShell _ _ _ _ _ _ _ pt tu
    simp [low,high,p0,q0,pn,qn]
  have r := rule p q p0.ne' q0.ne' pn.ne' qn.ne'
  refine ⟨r,?_,?_⟩
  · intro meet; constructor
    · intro h; have eq := r.mp h; let s := q 0/p 0; let S := q n/p n
      have l i (ik : i≤k) : q i=s*p i := by
        dsimp only [s]; have z := (div_eq_div_iff p0.ne' q0.ne').mp (eq i ik).1
        field_simp [p0.ne']; linear_combination -z
      have v i (hi : i≤n) (ik : n-i≤k) : q i=S*p i := by
        have z := (div_eq_div_iff pn.ne' qn.ne').mp (eq (n-i) ik).2
        rw [Nat.sub_sub_self hi] at z; dsimp only [S]; field_simp [pn.ne']; linear_combination -z
      have tie := (l k le_rfl).symm.trans (v k cut.le (by omega))
      have scale := mul_right_cancel₀ (pos k cut.le).1.ne' tie
      refine ⟨s,div_pos q0 p0,?_⟩; intro i hi; by_cases h : i≤k; · exact l _ h
      rw [scale]; exact v i hi (by omega)
    · rintro ⟨s,ps,h⟩; apply r.mpr; intro i ik; dsimp only [low,high]
      rw [h 0 (by omega),h n le_rfl,h i (by omega),h (n-i) (by omega)]
      constructor <;> field_simp [ps.ne',p0.ne',pn.ne']
  · intro gap Q; have zero : Q 0=2*p 0 := by simp [Q]
    have endv : Q n=p n := by simp [Q,not_le.mpr cut]
    refine ⟨(rule p Q p0.ne' (zero ▸ mul_ne_zero (by norm_num) p0.ne')
      pn.ne' (endv ▸ pn.ne')).mpr ?_,?_⟩
    · intro i hi; dsimp only [low,high]; rw [zero,endv,show Q i=2*p i by simp [Q,hi],
          show Q (n-i)=p (n-i) by simp [Q,show ¬n-i≤k by omega]]
      constructor <;> field_simp
    · rintro ⟨s,h⟩; have l := h 0 (Nat.zero_le _); have e := h n le_rfl
      rw [zero] at l; rw [endv] at e
      have two := mul_right_cancel₀ p0.ne' l; rw [←two] at e; linarith only [pn,e]

end MathlibExt.Probability

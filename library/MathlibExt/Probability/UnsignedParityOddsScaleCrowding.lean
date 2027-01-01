/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Many odds scales from one unsigned parity reading

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent repetitions, pp. 22–23. Vadhan considers independent randomized trials. We
record the absolute even-minus-odd bias of a heterogeneous activation panel.
-/

@[expose] public section
namespace MathlibExt.Probability.UnsignedParityOddsScaleCrowding
open Finset Set

/-- **Absolute even-minus-odd bias of independent labels with a common odds scale.**
Label $i$ has activation odds $x/a_i$ for positive scale and thresholds.
Its signed parity mean is $(a_i-x)/(a_i+x)$. Independence multiplies these
means. Taking absolute values discards the direction of the parity bias.
For a finite nonempty roster, the probability that only label $i$ activates is $x/a_i$
times the positive probability that all labels are inactive. Conditioning on exactly one
activation therefore gives label probabilities proportional to $1/a_i$, independent of $x$.
For an empty roster the conditioning event is impossible.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent repetitions, pp. 22–23. Vadhan studies independent repetitions. This
experiment keeps an unsigned parity reading rather than the majority of the trials. -/
noncomputable def bias {I : Type*} [Fintype I] (a : I → ℝ) (x : ℝ) :=
  ∏ i,|(a i-x)/(a i+x)|

/-- **A prescribed nonzero parity bias can hide two disjoint odds scales per label.**
For any positive roster size and any fixed target bias strictly between zero
and one, choose one geometric progression of distinct positive thresholds.
On each side of every threshold is a positive common scale giving precisely
the target reading. All these open intervals are disjoint, with even powers
of the same ratio separating neighboring pairs. The thresholds, hence the
conditional singleton proportions, remain fixed for all the fits.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent repetitions, pp. 22–23. Vadhan analyzes repeated independent decisions. Here
the ambiguity of a common odds multiplier is unbounded even with the unsigned bias fixed in
advance. -/
theorem crowd (n : ℕ) (pn : 0 < n) (y : ℝ) (py : y ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ R : ℝ,1<R ∧ let a := fun i : Fin n ↦ R^(2*i.val+1)
      ∀ i : Fin n,∃ l∈Set.Ioo (R^(2*i.val)) (a i),∃ r∈Set.Ioo (a i) (R^(2*(i.val+1))),
        bias a l=y ∧ bias a r=y := by
  let v := (1+y)/2; let q := v^((n:ℝ)⁻¹)
  have pv : 0<v := by dsimp [v]; linarith only [py.1]
  have lv : v<1 := by dsimp [v]; linarith only [py.2]
  have nn : (0:ℝ)<n := by exact_mod_cast pn
  have pq : 0<q := Real.rpow_pos_of_pos pv _
  have lq : q<1 := Real.rpow_lt_one pv.le lv (inv_pos.mpr nn)
  have power : q^n=v := Real.rpow_inv_natCast_pow pv.le pn.ne'
  let R := (1+q)/(1-q); have den : 0<1-q := sub_pos.mpr lq
  have high : 1<R := (lt_div_iff₀ den).mpr (by linarith only [pq])
  have pp : 0<R := zero_lt_one.trans high
  have factor : R*(1-q)=1+q := div_mul_cancel₀ _ den.ne'
  refine ⟨R,high,?_⟩; intro a
  have gap (u v : ℝ) (pu : 0<u) (pv : 0<v) (sep : R*u≤v ∨ R*v≤u) : q≤|(u-v)/(u+v)| := by
    rw [abs_div,abs_of_pos (add_pos pu pv)]; apply (le_div_iff₀ (add_pos pu pv)).mpr
    rcases sep with h|h
    · apply le_trans _ (neg_le_abs _); have eq := congrArg (·*u) factor
      nlinarith only [mul_le_mul_of_nonneg_right h den.le,eq]
    · apply le_trans _ (le_abs_self _); have eq := congrArg (·*v) factor
      nlinarith only [mul_le_mul_of_nonneg_right h den.le,eq]
  have guard (j : ℕ) : y<bias a (R^(2*j)) := by
    have e := prod_le_prod₀ (s:=(univ:Finset (Fin n))) (f:=fun _ ↦ q)
      (g:=fun i ↦ |(a i-R^(2*j))/(a i+R^(2*j))|) (fun _ _ ↦ pq.le) (fun i _ ↦ by
        apply gap _ _ (pow_pos pp _) (pow_pos pp _); rcases le_or_gt j i.val with h|h
        · right; rw [mul_comm,←pow_succ]; exact pow_le_pow_right₀ high.le (by omega)
        · left; rw [mul_comm,←pow_succ]; exact pow_le_pow_right₀ high.le (by omega))
    simp only [prod_const,card_univ,Fintype.card_fin,power] at e
    exact (show y<v by dsimp [v]; linarith only [py.2]).trans_le e
  have zero (i : Fin n) : bias a (a i)=0 := prod_eq_zero (mem_univ i) (by simp)
  have cont (b c : ℝ) (pb : 0<b) : ContinuousOn (bias a) (Set.Icc b c) := by
    intro x hx; apply ContinuousAt.continuousWithinAt
    change ContinuousAt (fun x : ℝ ↦ ∏ i, |(a i-x)/(a i+x)|) x
    have px : 0<x := pb.trans_le hx.1
    have nz (i : Fin n) : a i + x ≠ 0 := (add_pos (pow_pos pp _) px).ne'
    fun_prop (disch := exact nz _)
  intro i; let j := i.val
  have less : R^(2*j)<a i := pow_lt_pow_right₀ high (by dsimp [j]; omega)
  have more : a i<R^(2*(j+1)) := pow_lt_pow_right₀ high (by dsimp [j]; omega)
  have left := guard j; have right := guard (j+1); have z := zero i
  obtain ⟨l,hl,el⟩ := intermediate_value_Icc' less.le (cont _ _ (pow_pos pp _))
    (show y∈Set.Icc (bias a (a i)) (bias a (R^(2*j))) from ⟨z ▸ py.1.le,left.le⟩)
  obtain ⟨r,hr,er⟩ := intermediate_value_Icc more.le (cont _ _ (pow_pos pp _))
    (show y∈Set.Icc (bias a (a i)) (bias a (R^(2*(j+1)))) from ⟨z ▸ py.1.le,right.le⟩)
  have pl : l≠a i := fun e ↦ py.1.ne (z.symm.trans (e ▸ el))
  have pr : a i≠r := fun e ↦ py.1.ne (z.symm.trans (e ▸ er))
  refine ⟨l,⟨lt_of_le_of_ne hl.1 (fun e ↦ left.ne (e ▸ el.symm)),lt_of_le_of_ne hl.2 pl⟩,
    r,⟨lt_of_le_of_ne hr.1 pr,lt_of_le_of_ne hr.2 (fun e ↦ right.ne (e ▸ er.symm))⟩,el,er⟩

end MathlibExt.Probability.UnsignedParityOddsScaleCrowding

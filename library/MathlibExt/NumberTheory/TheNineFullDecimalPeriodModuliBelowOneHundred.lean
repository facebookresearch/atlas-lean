/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.OfDigits
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Full decimal periods below one hundred -/

namespace MetaMathlibExt
open scoped Fin.NatCast

private def repeatBlock {k : ℕ} [NeZero k] (b : Fin k → Fin 10) (n : ℕ) : Fin 10 := b (n : Fin k)

private lemma block_value {k : ℕ} [NeZero k] (b : Fin k → Fin 10) :
    Real.ofDigits (repeatBlock b) =
      (∑ i ∈ Finset.range k, Real.ofDigitsTerm (repeatBlock b) i) +
        ((10:ℝ)^k)⁻¹ * Real.ofDigits (repeatBlock b) := by
  have H (i : ℕ) : repeatBlock b (i+k)=repeatBlock b i := by
    apply congrArg b; apply Fin.ext; simp only [Fin.val_natCast,Nat.add_mod_right]
  simpa only [H,Nat.cast_ofNat] using Real.ofDigits_eq_sum_add_ofDigits (repeatBlock b) k

private lemma powIff (b k : ℕ) : (10:ZMod b)^k=1 ↔ Nat.powMod 10 k b=1%b := by
  rw [Nat.powMod_def]; simpa only [Nat.ModEq,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat] using
    (ZMod.natCast_eq_natCast_iff (10^k) 1 b)
private def nine : Finset ℕ := {7,17,19,23,29,47,59,61,97}
private def tab (b : ℕ) : Prop := Nat.powMod 10 (b-1) b=1%b ∧
  ∀ i : Fin 99, i.val < b-1 → 0 < i.val → Nat.powMod 10 i.val b≠1%b
private lemma classify (b : ℕ) (lo : 2 ≤ b) (hi : b < 100) (cop : b.Coprime 10) :
    orderOf (10:ZMod b)=b-1 ↔ b∈nine := by
  have h : orderOf (10:ZMod b)=b-1 ↔ tab b := by
    rw [orderOf_eq_iff (by omega)]; unfold tab; rw [powIff]; apply and_congr_right; intro _
    constructor
    · intro H i L P; exact (powIff b i).not.mp (H _ L P)
    · intro H i L P; exact (powIff b i).not.mpr (H ⟨i,by omega⟩ L P)
  rw [h]; exact (show ∀ i : Fin 100, 2 ≤ i.val → i.val.Coprime 10 → (tab i.val ↔ i.val∈nine) by
    unfold tab nine; decide +kernel) ⟨b,hi⟩ lo cop
private lemma least (b : ℕ) (lo : 2 ≤ b) (cop : b.Coprime 10) :
    IsLeast {k : ℕ | 0<k ∧ b∣10^k-1} (orderOf (10:ZMod b)) := by
  let _ : NeZero b := ⟨by omega⟩
  have unit : IsUnit (10:ZMod b) := (ZMod.isUnit_iff_coprime 10 b).mpr cop.symm
  obtain ⟨u,hu⟩ := unit
  have pos : 0<orderOf (10:ZMod b) := by rw [← hu,orderOf_units]; exact orderOf_pos _
  have div (k : ℕ) : b∣10^k-1 ↔ orderOf (10:ZMod b)∣k := by
    rw [orderOf_dvd_iff_pow_eq_one,powIff,Nat.powMod_def]
    exact (Nat.modEq_iff_dvd' (Nat.one_le_pow k 10 (by decide))).symm.trans eq_comm
  refine ⟨⟨pos,(div _).mpr dvd_rfl⟩,?_⟩; rintro k ⟨P,K⟩; exact Nat.le_of_dvd P ((div k).mp K)
private def d17 : Fin 16 → Fin 10 := ![0,5,8,8,2,3,5,2,9,4,1,1,7,6,4,7]
private lemma value17 : Real.ofDigits (repeatBlock d17)=1/17 := by
  have H := block_value d17
  have sum : (∑ i ∈ Finset.range 16, Real.ofDigitsTerm (repeatBlock d17) i) =
      (588235294117647:ℝ)/10000000000000000 := by
    norm_num [Finset.sum_range_succ,Real.ofDigitsTerm,repeatBlock,d17,Fin.isValue]
  rw [sum] at H; norm_num at H; linarith
private def d19 : Fin 18 → Fin 10 := ![0,5,2,6,3,1,5,7,8,9,4,7,3,6,8,4,2,1]
private lemma value19 : Real.ofDigits (repeatBlock d19)=1/19 := by
  have H := block_value d19
  have sum : (∑ i ∈ Finset.range 18, Real.ofDigitsTerm (repeatBlock d19) i) =
      (52631578947368421:ℝ)/1000000000000000000 := by
    norm_num [Finset.sum_range_succ,Real.ofDigitsTerm,repeatBlock,d19,Fin.isValue]
  rw [sum] at H; norm_num at H; linarith

/-- **Exactly nine denominators below one hundred have full decimal period.**
For $2\le b<100$ coprime to $10$, the decimal expansion of $1/b$ has period length equal to the
order of $10$ modulo $b$, and this length is the maximum $b-1$ exactly for
$b=7,17,19,23,29,47,59,61,97$. The decimals for $1/17$ and $1/19$ repeat `0588235294117647` and
`052631578947368421`, respectively, starting immediately after the decimal point.

Source: K. Conrad, [*Orders of units in modular arithmetic*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/ordersmodm.pdf),
Theorem 4.5 and the paragraph after Remark 4.9, pp. 7–8. The bounded order and minimality
certificates are derived here. -/
public theorem the_nine_full_decimal_period_moduli_below_one_hundred :
    (∀ b : ℕ, 2≤b → b<100 → b.Coprime 10 →
      IsLeast {k : ℕ | 0<k ∧ b∣10^k-1} (orderOf (10:ZMod b)) ∧
      (orderOf (10:ZMod b)=b-1 ↔ b∈({7,17,19,23,29,47,59,61,97}:Finset ℕ))) ∧
    Real.ofDigits (fun n : ℕ ↦ (![0,5,8,8,2,3,5,2,9,4,1,1,7,6,4,7] : Fin 16 → Fin 10) n)=1/17 ∧
    Real.ofDigits (fun n : ℕ ↦
      (![0,5,2,6,3,1,5,7,8,9,4,7,3,6,8,4,2,1] : Fin 18 → Fin 10) n)=1/19 := by
  exact ⟨fun b lo hi h ↦ ⟨least b lo h,classify b lo hi h⟩,value17,value19⟩

end MetaMathlibExt

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.TheoryOfComputation.CounterGroup.Encoding
public import Mathlib.RingTheory.HahnSeries.PowerSeries
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Polynomial slots

The Laurent coefficients provide polynomial-valued coordinates on which a difference of units
acts as multiplication by the polynomial variable. A function on counter vectors extends
additively in each polynomial slot.
-/

@[expose] public noncomputable section

namespace CounterGroup.Model

open Polynomial Function

abbrev K := ZMod 2
abbrev P := Polynomial K
abbrev R := HahnSeries ℤ P

def pole : R := HahnSeries.single (-1) 1

def shift (a : P) : R := pole + HahnSeries.C a

theorem unit_shift (a : P) : IsUnit (shift a) := by
  have hu : IsUnit pole := by
    refine isUnit_iff_exists_inv.mpr ⟨HahnSeries.single 1 1, ?_⟩
    simp [pole, HahnSeries.single_mul_single, ← HahnSeries.C_apply]
  have hv : IsUnit (1 + PowerSeries.X * PowerSeries.C a : PowerSeries P) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp
  have h := hu.mul (hv.map (HahnSeries.ofPowerSeries ℤ P))
  simpa only [map_add, map_one, map_mul, HahnSeries.ofPowerSeries_X, HahnSeries.ofPowerSeries_C,
    mul_add, mul_one, ← mul_assoc, pole, HahnSeries.single_mul_single, neg_add_cancel,
    ← HahnSeries.C_apply, shift, one_mul] using h

def unit (a : P) := (unit_shift a).unit

@[simp] theorem unit_val (a : P) : (unit a : R) = shift a := rfl

@[simp] theorem unit_add (a : P) : (unit (a + 1) : R) = (unit a : R) + 1 := by
  simp [shift, add_assoc]

def read (x : R) : P := x.coeff 0

@[simp] theorem read_add (x y : R) : read (x + y) = read x + read y := by simp [read]
@[simp] theorem read_one : read 1 = 1 := by simp [read]

theorem read_tick (x : R) : read ((unit X : R) * x) - read ((unit 0 : R) * x) = X * read x := by
  rw [unit_val, unit_val, shift, shift, map_zero, add_zero, add_mul, read_add, add_sub_cancel_left]
  simp [read, HahnSeries.C_apply]

abbrev Contents := ℕ → ℕ
abbrev Inputs := ℕ → P

def extend : List ℕ → Inputs → (Contents → K) → K
  | [], _, f => f 0
  | i :: l, v, f => (v i).sum fun n a => a * extend l v (fun r => f (update r i n))

theorem extend_congr {l : List ℕ} {v w : Inputs} (h : ∀ i ∈ l, v i = w i) (f : Contents → K) :
    extend l v f = extend l w f := by
  induction l generalizing f with
  | nil => rfl
  | cons i l ih =>
    rw [extend, extend, h i (by simp)]
    congr 1
    funext n a
    rw [ih (fun j hj => h j (List.mem_cons_of_mem _ hj))]

theorem extend_add {l : List ℕ} (hd : l.Nodup) {i : ℕ} (hi : i ∈ l) (v : Inputs)
    (a b : P) (f : Contents → K) :
    extend l (update v i (a+b)) f = extend l (update v i a) f + extend l (update v i b) f := by
  induction l generalizing f with
  | nil => simp at hi
  | cons j l ih =>
    obtain ⟨hne, ht⟩ := List.nodup_cons.mp hd
    rcases List.mem_cons.mp hi with rfl | hi
    · have e (c : P) (g : Contents → K) : extend l (update v i c) g = extend l v g :=
        extend_congr (l := l) (fun k hk =>
          Function.update_of_ne (show k ≠ i by rintro rfl; contradiction) _ v) _
      simp only [extend, update_self, e]
      exact Polynomial.sum_add_index _ _ _ (by simp) (by intros; rw [add_mul])
    · have hji : j ≠ i := by rintro rfl; contradiction
      simp only [extend, update_of_ne hji, ih ht hi, mul_add, Polynomial.sum_add]

theorem extend_add_at {l : List ℕ} (hd : l.Nodup) {i : ℕ} (hi : i ∈ l)
    {u v w : Inputs} (ha : u i = v i + w i) (hv : ∀ j, j ≠ i → v j = u j)
    (hw : ∀ j, j ≠ i → w j = u j) (f : Contents → K) :
    extend l u f = extend l v f + extend l w f := by
  have e (y : Inputs) (h : ∀ j, j ≠ i → y j = u j) : update u i (y i) = y := by
    funext j; by_cases hj : j = i
    · subst j; simp
    · rw [update_of_ne hj, h j hj]
  simpa only [← ha, update_eq_self, e v hv, e w hw] using extend_add hd hi u (v i) (w i) f

private theorem sum_shift (p : P) (F : ℕ → K) :
    (X * p).sum (fun n a => a * F n) = p.sum (fun n a => a * F (n+1)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [mul_add, Polynomial.sum_add_index _ _ _ (by simp) (by intros; rw [add_mul]),
      Polynomial.sum_add_index p q _ (by simp) (by intros; rw [add_mul]), hp, hq]
  | monomial n a =>
    rw [show X * monomial n a = monomial (n+1) a by
      rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, pow_succ]; ring]
    simp

def bump (i : ℕ) (r : Contents) := update r i (r i + 1)

theorem extend_tick {l : List ℕ} (hd : l.Nodup) {i : ℕ} (hi : i ∈ l) (v : Inputs)
    (f : Contents → K) :
    extend l (update v i (X * v i)) f = extend l v (fun r => f (bump i r)) := by
  induction l generalizing f with
  | nil => simp at hi
  | cons j l ih =>
    obtain ⟨hne, ht⟩ := List.nodup_cons.mp hd
    rcases List.mem_cons.mp hi with rfl | hi
    · have e (g : Contents → K) : extend l (update v i (X * v i)) g = extend l v g :=
        extend_congr (l := l) (fun k hk =>
          Function.update_of_ne (show k ≠ i by rintro rfl; contradiction) _ v) _
      simp only [extend, update_self, e, bump, update_idem]
      exact sum_shift _ (fun n => extend l v fun r => f (update r i n))
    · have hji : j ≠ i := by rintro rfl; contradiction
      have e (r : Contents) (n : ℕ) : update (bump i r) j n = bump i (update r j n) := by
        simp only [bump, update_of_ne hji.symm, update_comm hji.symm]
      simp only [extend, update_of_ne hji, ih ht hi, e]

theorem extend_close {l : List ℕ} (hd : l.Nodup) {i : ℕ} (hi : i ∈ l) (v : Inputs)
    (f : Contents → K) (m : ℕ) :
    extend l (update v i (X ^ m)) f = extend (l.erase i) v (fun r => f (update r i m)) := by
  induction l generalizing f with
  | nil => simp at hi
  | cons j l ih =>
    obtain ⟨hne, ht⟩ := List.nodup_cons.mp hd
    rcases List.mem_cons.mp hi with rfl | hi
    · rw [extend, update_self, List.erase_cons_head, ← monomial_one_right_eq_X_pow,
        Polynomial.sum_monomial_index _ _ (by simp), one_mul]
      exact extend_congr (l := l) (fun k hk =>
          Function.update_of_ne (show k ≠ i by rintro rfl; contradiction) _ v) _
    · have hji : j ≠ i := by rintro rfl; contradiction
      rw [List.erase_cons_tail (by simpa using hji : ¬ (j == i) = true), extend, extend,
        update_of_ne hji]
      simp only [ih ht hi, update_comm hji.symm]

end CounterGroup.Model

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PrimeCounting.LogPrimeEnvelope.Packing
public import Mathlib.Data.Int.ModEq
public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Soundness of the packed comparison

Multiplying a string of digits by 1 − 8192 takes successive differences.
Thus the packed jumps represent this multiple of the desired digit string,
modulo the power of 8192 at the end of the block. Perform the comparison
in the integers, so the summands need no individual bound. Only the final
digits must belong to [0, 8192).
-/

namespace MetaMathlibExt.LogPrimeEnvelope

open Finset TrifonovCovering

/-- Sum of natural quotients of `u` by the entries of `l`, in the integers. -/
@[expose] public def floors (l : List ℕ) (u : ℕ) : ℤ :=
  (l.map fun d => ((u / d : ℕ) : ℤ)).sum

/-- Number of thresholds in `l` at or below `u`, counted with multiplicity. -/
@[expose] public def countSteps (l : List ℕ) (u : ℕ) : ℤ :=
  (l.map fun t => if t ≤ u then (1 : ℤ) else 0).sum

private theorem shift (x i : ℕ) : x <<< (13 * i) = x * 8192 ^ i := by
  rw [Nat.shiftLeft_eq, pow_mul]
  rfl

private theorem series_eq (d fuel t : ℕ) (ht : t < 2 ^ fuel) :
    series (13 * d) fuel t = ∑ i ∈ range t, 8192 ^ (i * d) := by
  induction fuel generalizing t with
  | zero =>
    have : t = 0 := by omega
    simp [this, series]
  | succ fuel ih =>
    rw [pow_succ] at ht
    by_cases h : t = 0
    · simp [h, series]
    rw [series, ite_eq_right h]
    let k := t / 2
    have hdouble : (∑ i ∈ range k, 8192 ^ (i * d) : ℕ) +
        ((∑ i ∈ range k, 8192 ^ (i * d) : ℕ) <<< (k * (13 * d))) =
        ∑ i ∈ range (2 * k), 8192 ^ (i * d) := by
      rw [show k * (13 * d) = 13 * (k * d) by ring, shift, two_mul,
        sum_range_add, Finset.sum_mul]
      congr 1
      apply sum_congr rfl
      intro i _
      rw [← pow_add, add_mul, add_comm]
    dsimp only
    rw [ih k (by unfold k; omega), hdouble]
    split
    · rw [show 2 * k = t by unfold k; omega]
    · rw [show 2 * k * (13 * d) = 13 * (2 * k * d) by ring, shift, one_mul,
        ← sum_range_succ (fun i => (8192 : ℕ) ^ (i * d))]
      rw [show 2 * k + 1 = t by unfold k; omega]

-- An extra quotient occurs exactly when the next endpoint is divisible by d.
private theorem next_jump {a n d : ℕ} (hd : 0 < d) (h : d ∣ n + a + 1) :
    ((n + a) / d - a / d) * d + (d - a % d) = n + 1 := by
  have hm := Nat.div_mul_cancel h
  rw [Nat.succ_div, ite_eq_left h, add_mul, one_mul] at hm
  have ha := Nat.mod_add_div a d
  rw [mul_comm d] at ha
  rw [Nat.sub_mul]
  have := Nat.sub_add_cancel (Nat.mod_lt a hd).le
  have := Nat.sub_add_cancel (Nat.mul_le_mul_right d
    (Nat.div_le_div_right (c := d) (Nat.le_add_left a n)))
  omega

private theorem jump_succ (a n d : ℕ) (hd : 0 < d) (hn : n + a + 1 < 2 ^ 22) :
    (jump a (n + 2) d : ℤ) = jump a (n + 1) d +
      (((((n + 1 + a) / d : ℕ) : ℤ) - ((n + a) / d : ℕ)) * 8192 ^ (n + 1)) := by
  have h1 : n + 1 + a = n + a + 1 := by omega
  have h2 : (n + a + 1) / d - a / d < 2 ^ 22 :=
    lt_of_le_of_lt (Nat.sub_le _ _) (lt_of_le_of_lt (Nat.div_le_self _ _) hn)
  have h3 : (n + a) / d - a / d < 2 ^ 22 := by
    exact lt_of_le_of_lt (Nat.sub_le _ _) (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))
  simp only [jump, show n + 2 - 1 = n + 1 by omega, Nat.add_sub_cancel, h1,
    series_eq d 22 _ h2, series_eq d 22 _ h3, shift]
  rw [Nat.succ_div (a := n + a) (b := d)]
  split
  · rename_i h
    have hle : a / d ≤ (n + a) / d := Nat.div_le_div_right (Nat.le_add_left a n)
    rw [show (n + a) / d + 1 - a / d = (n + a) / d - a / d + 1 by omega,
      sum_range_succ, add_mul, ← pow_add, next_jump hd h]
    push_cast
    ring
  · simp

private def value (f : ℕ → ℤ) (n : ℕ) := ∑ i ∈ range n, f i * 8192 ^ i

-- The terminal term is a multiple of the modulus.
private theorem differences (z : ℕ → ℕ) (f : ℕ → ℤ) (n : ℕ)
    (h₀ : (z 1 : ℤ) = f 0)
    (hs : ∀ i, i + 1 < n →
      (z (i + 2) : ℤ) = z (i + 1) + (f (i + 1) - f i) * 8192 ^ (i + 1))
    (hn : 0 < n) :
    (z n : ℤ) ≡ -8191 * value f n [ZMOD 8192 ^ n] := by
  obtain _ | n := n
  · omega
  suffices h : (z (n + 1) : ℤ) + 8191 * value f (n + 1) = f n * 8192 ^ (n + 1) by
    rw [Int.modEq_iff_dvd]
    exact ⟨-f n, by linear_combination -h⟩
  clear hn
  induction n with
  | zero => simp [value, h₀]; ring
  | succ n ih =>
    specialize ih (fun i hi => hs i (by omega))
    rw [hs n (by omega)]
    unfold value at *
    rw [sum_range_succ _ (n + 1), pow_succ _ (n + 1)]
    linear_combination ih

private theorem value_add (f g : ℕ → ℤ) (n : ℕ) :
    value (fun i => f i + g i) n = value f n + value g n := by
  simp only [value, add_mul, sum_add_distrib]

private theorem pack_congr (a n : ℕ) (l : List ℕ) (hl : ∀ d ∈ l, 0 < d)
    (hn : 0 < n) (ha : n + a ≤ 2 ^ 22) :
    (pack a n l : ℤ) ≡ -8191 * value (fun i => floors l (i + a)) n [ZMOD 8192 ^ n] := by
  induction l with
  | nil => simp [value, pack, floors]
  | cons d l ih =>
    have hd := hl d List.mem_cons_self
    have h := differences (fun k => jump a k d) (fun i => ((i + a) / d : ℕ)) n
      (by simp [jump, series, Nat.shiftLeft_eq]) (fun i hi => jump_succ a i d hd (by omega)) hn
    simp only [pack, Int.natCast_add, floors, List.map_cons, List.sum_cons]
    rw [value_add, mul_add]
    exact h.add (ih fun e he => hl e (List.mem_cons_of_mem _ he))

private theorem step_congr (a n : ℕ) (l : List ℕ) (hn : 0 < n) :
    (step a n l : ℤ) ≡ -8191 * value (fun i => countSteps l (i + a)) n [ZMOD 8192 ^ n] := by
  induction l with
  | nil => simp [step, countSteps, value]
  | cons t l ih =>
    simp only [step, Int.natCast_add, countSteps, List.map_cons, List.sum_cons]
    rw [value_add, mul_add]
    refine Int.ModEq.add ?_ ih
    apply differences (fun k => if t < a + k then 1 <<< (13 * (t - a)) else 0)
      (fun i => if t ≤ i + a then 1 else 0) n _ _ hn
    · by_cases ht : t ≤ a
      · simp [ht, Nat.sub_eq_zero_of_le ht, show t < a + 1 by omega]
      · simp [ht, show ¬t < a + 1 by omega]
    · intro i _
      by_cases ht : t = i + 1 + a
      · simp [ht, shift, show i + 1 + a < a + (i + 2) by omega,
          show ¬i + 1 + a < a + (i + 1) by omega]
      · split_ifs <;> omega

-- Use Nat.geomSum_eq for the exact division in the prefix sum.
private theorem spread_eq (n z : ℕ) :
    (spread n z : ℤ) = z * ∑ i ∈ range n, (8192 : ℤ) ^ i := by
  rw [spread, shift, ← Nat.mul_sub_one,
    Nat.mul_div_assoc z (Nat.sub_one_dvd_pow_sub_one 8192 n),
    ← Nat.geomSum_eq (m := 8192) (by decide) n]
  push_cast
  rfl

private theorem constant_congr (n : ℕ) :
    ((1 <<< (13 * n + 48) : ℕ) : ℤ) + 4097 ≡
      -8191 * value (fun _ => 4097) n [ZMOD 8192 ^ n] := by
  rw [value, ← Finset.mul_sum, Int.modEq_iff_dvd, Nat.shiftLeft_eq,
    pow_add, pow_mul]
  push_cast
  refine ⟨-4097 - 2 ^ 48, ?_⟩
  linear_combination -4097 * geom_sum_mul (8192 : ℤ) n

private theorem spread_congr {z n : ℕ} {v : ℤ}
    (h : (z : ℤ) ≡ -8191 * v [ZMOD 8192 ^ n]) :
    (spread n z : ℤ) ≡ v [ZMOD 8192 ^ n] := by
  rw [spread_eq]
  apply (h.mul_right _).trans
  rw [Int.modEq_iff_dvd]
  exact ⟨v, by linear_combination v * geom_sum_mul (8192 : ℤ) n⟩

private theorem value_bounds {f : ℕ → ℤ} {n : ℕ}
    (hf : ∀ i < n, 0 ≤ f i ∧ f i < 8192) : 0 ≤ value f n ∧ value f n < 8192 ^ n := by
  induction n with
  | zero => simp [value]
  | succ n ih =>
    obtain ⟨h₁, h₂⟩ := ih fun i hi => hf i (by omega)
    obtain ⟨h₃, h₄⟩ := hf n (by omega)
    have h₅ := mul_le_mul_of_nonneg_right (show f n ≤ 8191 by omega)
      (show 0 ≤ (8192 : ℤ) ^ n by positivity)
    rw [show value f (n + 1) = value f n + f n * 8192 ^ n from sum_range_succ _ _, pow_succ]
    exact ⟨add_nonneg h₁ (by positivity), by omega⟩

-- Discard the terms above i by reducing the modulus. The lower terms have
-- quotient zero, so dividing by the place value leaves exactly the i-th digit.
private theorem digit {x n i : ℕ} {f : ℕ → ℤ}
    (h : (x : ℤ) ≡ value f n [ZMOD 8192 ^ n])
    (hf : ∀ j < n, 0 ≤ f j ∧ f j < 8192) (hi : i < n) :
    ((x / 2 ^ (13 * i) % 8192 : ℕ) : ℤ) = f i := by
  have hc : value f (i + 1) ≡ value f n [ZMOD 8192 ^ (i + 1)] := by
    rw [Int.modEq_iff_dvd, value, value, ← sum_range_add_sum_Ico _ hi, add_sub_cancel_left]
    exact Finset.dvd_sum fun j hj => dvd_mul_of_dvd_right (pow_dvd_pow _ (mem_Ico.mp hj).1) _
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp
    (hc.trans (Int.ModEq.of_dvd (pow_dvd_pow _ hi) h.symm))
  have hx : (x : ℤ) = value f i + (f i + k * 8192) * 8192 ^ i := by
    rw [value, sum_range_succ, pow_succ] at hk
    unfold value
    linear_combination hk
  obtain ⟨h₁, h₂⟩ := value_bounds (n := i) fun j hj => hf j (by omega)
  rw [pow_mul, show (2 : ℕ) ^ 13 = 8192 by decide, Int.natCast_emod,
    Int.natCast_ediv, Int.natCast_pow, hx]
  norm_num only [Nat.cast_ofNat]
  rw [Int.add_mul_ediv_right _ _ (by positivity), Int.ediv_eq_zero_of_lt h₁ h₂,
    zero_add, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (hf i hi).1 (hf i hi).2]

/-- On a nonempty block starting at `a` with exclusive end at most 2^22, a
successful test proves the signed floor sum bound at every offset. Both divisor
lists must be positive, and the step majorant minus the signed sum must lie
in [-4096, 4096) throughout the block. -/
public theorem block {a n : ℕ} {p m s : List ℕ}
    (hp : ∀ d ∈ p, 0 < d) (hm : ∀ d ∈ m, 0 < d)
    (hn : 0 < n) (ha : n + a ≤ 2 ^ 22)
    (guard : ∀ i < n,
      let w := 1 + countSteps s (i + a) - (floors p (i + a) - floors m (i + a))
      (-4096 : ℤ) ≤ w ∧ w < 4096)
    (ok : good a n p m s = true) (i : ℕ) (hi : i < n) :
    floors p (i + a) - floors m (i + a) ≤ 1 + countSteps s (i + a) := by
  let x := (1 <<< (13 * n + 48)) + 4097 + step a n s + pack a n m
  let z := x - pack a n p
  let mask := periodicMask 13 n <<< 12
  let f (j : ℕ) := 4097 + countSteps s (j + a) + floors m (j + a) - floors p (j + a)
  have hx : pack a n p ≤ x := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
  have ht : spread n z &&& mask = mask := eq_of_beq (Bool.and_eq_true_iff.mp ok).2
  have hc : (z : ℤ) ≡ -8191 * value f n [ZMOD 8192 ^ n] := by
    have h := (((constant_congr n).add (step_congr a n s hn)).add
      (pack_congr a n m hm hn ha)).sub (pack_congr a n p hp hn ha)
    rw [show (z : ℤ) = (x : ℤ) - pack a n p from Int.natCast_sub hx]
    unfold x f
    simp only [Int.natCast_add, Nat.cast_ofNat, value, sub_mul, add_mul,
      sum_sub_distrib, sum_add_distrib, mul_sub, mul_add] at h ⊢
    exact h
  have hf (j : ℕ) (hj : j < n) : 0 ≤ f j ∧ f j < 8192 := by
    have := guard j hj
    unfold f
    omega
  have hd := digit (spread_congr hc) hf hi
  have hb := congrArg (fun y : ℕ => y.testBit (13 * i + 12)) ht
  have hmask : mask.testBit (13 * i + 12) = true := by
    unfold mask
    rw [Nat.testBit_shiftLeft, decide_eq_true (by omega), Bool.true_and, Nat.add_sub_cancel,
      testBit_periodicMask (by decide), decide_eq_true_eq]
    exact ⟨Nat.mul_mod_right _ _, by omega⟩
  simp only [Nat.testBit_land, hmask, Bool.and_true] at hb
  rw [Nat.add_comm, Nat.testBit_add, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at hb
  norm_num at hb
  unfold f at hd
  omega

end MetaMathlibExt.LogPrimeEnvelope

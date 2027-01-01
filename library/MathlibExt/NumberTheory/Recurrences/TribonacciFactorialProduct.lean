/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Factorial.Basic
import MathlibExt.NumberTheory.TribonacciInt
import MathlibExt.NumberTheory.PerrinNegSquares
import MathlibExt.NumberTheory.DiophantineApproximation.MatveevTwoLogsComplex
import MathlibExt.NumberTheory.DiophantineApproximation.MatveevTwoLogsComplex.Internal.Certificate
import MathlibExt.Combinatorics.PrimeWalkLaplace.LaplaceRoots
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Tribonacci numbers that are products of factorials

A factorial product with 2-adic valuation `V` divides `(3 * V)!`. For a nonzero
Tribonacci number the valuation grows at most logarithmically with the absolute
index. Outside the finite search, the exponential lower bound for negative indices
uses the separation of two complex powers, first by an integer certificate and
then by the bound for two logarithms.
-/

namespace MetaMathlibExt.TribonacciFactorialProduct

open Real

-- Three consecutive values determine the sequence in either direction.
private theorem recurrence_ext {G : Type*} [AddCommGroup G] (f g : ℤ → G)
    (fstep : ∀ j, f (j + 3) = f (j + 2) + f (j + 1) + f j)
    (gstep : ∀ j, g (j + 3) = g (j + 2) + g (j + 1) + g j)
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) (n : ℤ) : f n = g n := by
  suffices f n = g n ∧ f (n + 1) = g (n + 1) ∧ f (n + 2) = g (n + 2) from this.1
  induction n using Int.induction_on with
  | zero => exact ⟨h0, h1, h2⟩
  | succ k ih =>
    rw [add_assoc, add_assoc]
    refine ⟨ih.2.1, ih.2.2, ?_⟩
    change f (↑k + 3) = g (↑k + 3)
    rw [fstep, gstep, ih.1, ih.2.1, ih.2.2]
  | pred k ih =>
    rw [sub_add_cancel, show -(k : ℤ) - 1 + 2 = -↑k + 1 by ring]
    refine ⟨?_, ih.1, ih.2.1⟩
    have u := fstep (-↑k - 1)
    have v := gstep (-↑k - 1)
    rw [sub_add_cancel, show -(k : ℤ) - 1 + 2 = -↑k + 1 by ring,
      show -(k : ℤ) - 1 + 3 = -↑k + 2 by ring] at u v
    rw [ih.1, ih.2.1, ih.2.2, v] at u
    exact (add_left_cancel u).symm

/-! ## Divisibility conditions for a factorial product -/

private structure Admissible (a : ℕ) : Prop where
  pos : 0 < a
  size : a ∣ (3 * a.factorization 2).factorial
  five : 5 ∣ a → 120 ∣ a
  seven : 7 ∣ a → 5040 ∣ a
  parity : ¬ 2 ∣ a → a = 1

private theorem factorial_filter {k : ℕ} (m : Fin (k + 1) → ℕ) (hm : ∀ i, 0 < m i) :
    Admissible (∏ i, (m i).factorial) := by
  have prime_factor (p : ℕ) (hp : p.Prime) (hd : p ∣ ∏ i, (m i).factorial) :
      p.factorial ∣ ∏ i, (m i).factorial := by
    obtain ⟨i, hi, h⟩ := (Nat.prime_iff.mp hp).dvd_finsetProd_iff _ |>.mp hd
    exact (Nat.factorial_dvd_factorial (hp.dvd_factorial.mp h)).trans
      (Finset.dvd_prod_of_mem _ hi)
  refine ⟨Nat.prod_factorial_pos _ _, ?_, prime_factor 5 (by decide),
    prime_factor 7 (by decide), ?_⟩
  · let f (i : Fin (k + 1)) := if m i = 1 then 0 else m i
    have hf (i) : (f i).factorial = (m i).factorial := by
      unfold f
      split <;> simp_all only [Nat.factorial_zero, Nat.factorial_one]
    have hle (i) : f i ≤ 3 * (m i).factorial.factorization 2 := by
      have hb : Nat.log 2 (m i) < Nat.log 2 (m i) + 2 := by omega
      rw [Nat.factorization_factorial Nat.prime_two hb]
      have hi : 1 ∈ Finset.Ico 1 (Nat.log 2 (m i) + 2) := by simp
      have h := Finset.single_le_sum (f := fun j => m i / 2 ^ j)
        (fun j _ => Nat.zero_le _) hi
      rw [pow_one] at h
      unfold f
      split <;> omega
    have he : (∏ i, (m i).factorial) ∣ (∑ i, f i).factorial := by
      simpa only [hf] using Nat.prod_factorial_dvd_factorial_sum Finset.univ f
    apply he.trans
    apply Nat.factorial_dvd_factorial
    rw [Nat.factorization_prod_apply (fun i _ => (Nat.factorial_pos (m i)).ne'),
      Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hle i
  · intro h
    apply Finset.prod_eq_one
    intro i hi
    have hi' : ¬ 2 ∣ (m i).factorial := fun hd => h (hd.trans (Finset.dvd_prod_of_mem _ hi))
    rw [Nat.prime_two.dvd_factorial] at hi'
    rw [show m i = 1 by have := hm i; omega, Nat.factorial_one]

/-! ## The finite search -/

private def v2 (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => if a % 2 ^ (i + 1) = 0 then i + 1 else v2 a i

private theorem v2_eq {a : ℕ} (ha : a ≠ 0) (i : ℕ) (h : ¬ 2 ^ (i + 1) ∣ a) :
    v2 a i = a.factorization 2 := by
  rw [Nat.prime_two.pow_dvd_iff_le_factorization ha] at h
  induction i with
  | zero => simp only [v2]; omega
  | succ i ih =>
    simp only [v2, ← Nat.dvd_iff_mod_eq_zero, Nat.prime_two.pow_dvd_iff_le_factorization ha]
    split
    · omega
    · exact ih (by assumption)

private def excluded (a : ℕ) : Bool :=
  decide (a = 0 ∨ ¬ 2 ^ 20 ∣ a ∧
    (¬ a ∣ (3 * v2 a 19).factorial ∨ (5 ∣ a ∧ ¬ 120 ∣ a) ∨ (7 ∣ a ∧ ¬ 5040 ∣ a)))

private theorem excluded_false {a : ℕ} (h : Admissible a) (he : excluded a = true) : False := by
  rcases of_decide_eq_true he with hz | ⟨hd, h'⟩
  · exact h.pos.ne' hz
  rw [v2_eq h.pos.ne' 19 hd] at h'
  exact h'.elim (fun hn => hn h.size)
    (fun t => t.elim (fun u => u.2 (h.five u.1)) (fun u => u.2 (h.seven u.1)))

private def walk (forward : Bool) (u v w : ℤ) : ℕ → Bool
  | 0 => true
  | j + 1 => excluded u.natAbs && walk forward v w (if forward then u + v + w else u - v - w) j

set_option maxHeartbeats 4000000 in
-- Kernel reduction checks both walks, including the terms of absolute index 6000.
private theorem walks :
    walk true 44 81 149 5993 = true ∧ walk false 5 7 (-20) 5991 = true := by
  decide +kernel

private theorem walk_at {u : ℕ → ℤ} (f : Bool)
    (hr : ∀ i, u (i + 3) = if f then u i + u (i + 1) + u (i + 2)
      else u i - u (i + 1) - u (i + 2))
    {d : ℕ} (hw : walk f (u 0) (u 1) (u 2) d = true) {i : ℕ} (hi : i < d) :
    excluded (u i).natAbs = true := by
  induction d generalizing i u with
  | zero => omega
  | succ d ih =>
    rw [walk, Bool.and_eq_true] at hw
    cases i with
    | zero => exact hw.1
    | succ i =>
      apply ih (u := fun t => u (t + 1)) _ _ (Nat.lt_of_succ_lt_succ hi)
      · exact fun j => hr (j + 1)
      · have h := hw.2
        rw [← hr 0] at h
        exact h

private abbrev indices : Finset ℤ := {-9, -8, -7, -5, -3, -2, 1, 2, 3, 4, 7}

-- At -6, 5 and 6 the absolute values are the odd numbers 3, 7 and 13.
private theorem central (n : ℤ) (lo : -9 ≤ n) (hi : n ≤ 7)
    (ha : Admissible (tribonacciInt n).natAbs) : n ∈ indices := by
  have hp := ha.pos
  have ho := ha.parity
  interval_cases n <;> first
    | decide
    | exact (absurd hp (by decide))
    | exact (absurd ho (by decide))

private theorem finite_range (n : ℤ) (hn : n.natAbs ≤ 6000)
    (ha : Admissible (tribonacciInt n).natAbs)
    (hf : walk true 44 81 149 5993 = true) (hb : walk false 5 7 (-20) 5991 = true) :
    n ∈ indices := by
  by_cases h : 8 ≤ n
  · let u (i : ℕ) := tribonacciInt (8 + (i : ℤ))
    have hr (i : ℕ) : u (i + 3) = u i + u (i + 1) + u (i + 2) := by
      unfold u
      push_cast
      simp only [← add_assoc]
      rw [tribonacciInt_add_three (8 + i)]
      abel
    have hu : walk true (u 0) (u 1) (u 2) 5993 = true := by
      rw [show u 0 = 44 by unfold u; decide, show u 1 = 81 by unfold u; decide,
        show u 2 = 149 by unfold u; decide]
      exact hf
    have he := walk_at (u := u) true hr hu (i := (n - 8).toNat) (by omega)
    rw [show u (n - 8).toNat = tribonacciInt n by
      unfold u
      apply congrArg tribonacciInt
      omega] at he
    exact (excluded_false ha he).elim
  by_cases l : n ≤ -10
  · let u (i : ℕ) := tribonacciInt (-10 - (i : ℤ))
    have hr (i : ℕ) : u (i + 3) = u i - u (i + 1) - u (i + 2) := by
      unfold u
      push_cast
      have e := tribonacciInt_add_three (-10 - ((i : ℤ) + 3))
      rw [show -10 - ((i : ℤ) + 3) + 3 = -10 - i by ring,
        show -10 - ((i : ℤ) + 3) + 2 = -10 - (i + 1 : ℤ) by ring,
        show -10 - ((i : ℤ) + 3) + 1 = -10 - (i + 2 : ℤ) by ring] at e
      linarith
    have hu : walk false (u 0) (u 1) (u 2) 5991 = true := by
      rw [show u 0 = 5 by unfold u; decide, show u 1 = 7 by unfold u; decide,
        show u 2 = -20 by unfold u; decide]
      exact hb
    have he := walk_at (u := u) false hr hu (i := (-10 - n).toNat) (by omega)
    rw [show u (-10 - n).toNat = tribonacciInt n by
      unfold u
      apply congrArg tribonacciInt
      omega] at he
    exact (excluded_false ha he).elim
  exact central n (by omega) (by omega) ha

/-! ## Lifting the period modulo 16 -/

private def Rec (T : ℤ → ℤ) : Prop :=
  ∀ j, T (j + 3) = T (j + 2) + T (j + 1) + T j

private theorem period (T : ℤ → ℤ) (h : Rec T) (n : ℤ) : (16 : ℤ) ∣ T (n + 32) - T n := by
  have e : T (n + 32) = 29249425 * T n + 45152016 * T (n + 1) + 53798080 * T (n + 2) := by
    linear_combination (norm := (norm_num [add_assoc]; ring))
      (29249425 : ℤ) * h n + 15902591 * h (n + 1) + 8646064 * h (n + 2) +
      4700770 * h (n + 3) + 2555757 * h (n + 4) + 1389537 * h (n + 5) +
      755476 * h (n + 6) + 410744 * h (n + 7) + 223317 * h (n + 8) +
      121415 * h (n + 9) + 66012 * h (n + 10) + 35890 * h (n + 11) +
      19513 * h (n + 12) + 10609 * h (n + 13) + 5768 * h (n + 14) + 3136 * h (n + 15) +
      1705 * h (n + 16) + 927 * h (n + 17) + 504 * h (n + 18) + 274 * h (n + 19) +
      149 * h (n + 20) + 81 * h (n + 21) + 44 * h (n + 22) + 24 * h (n + 23) +
      13 * h (n + 24) + 7 * h (n + 25) + 4 * h (n + 26) + 2 * h (n + 27) +
      h (n + 28) + h (n + 29)
  rw [e]
  omega

private theorem translate (T : ℤ → ℤ) (h : Rec T) (j s : ℤ) : 16 ∣ T (j + 32 * s) - T j := by
  induction s using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [show j + 32 * (k + 1 : ℤ) = j + 32 * k + 32 by ring]
    have e := period T h (j + 32 * k)
    omega
  | pred k ih =>
    have e := period T h (j + 32 * (-(k : ℤ) - 1))
    rw [show j + 32 * (-(k : ℤ) - 1) + 32 = j + 32 * (-(k : ℤ)) by ring] at e
    omega

private theorem difference_rec (T : ℤ → ℤ) (h : Rec T) (a : ℤ)
    (W : ℤ → ℤ) (hw : ∀ j, T (j + a) - T j = 16 * W j) : Rec W := by
  intro j
  have t := h (j + a)
  rw [show j + a + 3 = j + 3 + a by ring, show j + a + 2 = j + 2 + a by ring,
    show j + a + 1 = j + 1 + a by ring] at t
  linarith [hw j, hw (j + 1), hw (j + 2), hw (j + 3), h j]

-- Doubling a stride changes the quotient by a multiple of eight.
private theorem lift (T : ℤ → ℤ) (h : Rec T) (s : ℕ) :
    ∃ W : ℤ → ℤ, Rec W ∧ (∀ j, T (j + 32 * 2 ^ s) - T j = 2 ^ (s + 4) * W j) ∧
      ∀ j, 128 ∣ 16 * W j - (T (j + 32) - T j) := by
  induction s with
  | zero =>
    choose W hw using period T h
    refine ⟨W, difference_rec T h 32 W hw, ?_, ?_⟩
    · intro j
      simpa using hw j
    · intro j
      rw [hw]
      simp
  | succ s ih =>
    obtain ⟨W, hw, he, hv⟩ := ih
    let a : ℤ := 32 * 2 ^ s
    have ev (j : ℤ) : 16 ∣ W (j + a) - W j := translate W hw j (2 ^ s)
    choose V hV using ev
    have rh := difference_rec W hw a V hV
    refine ⟨fun j => W j + 8 * V j, ?_, ?_, ?_⟩
    · intro j
      dsimp only
      rw [hw j, rh j]
      ring
    · intro j
      have hj := he (j + a)
      have hj' := he j
      change T (j + a + a) - T (j + a) = _ at hj
      change T (j + a) - T j = _ at hj'
      rw [show j + 32 * 2 ^ (s + 1) = j + a + a by unfold a; ring]
      rw [show s + 1 + 4 = s + 4 + 1 by omega, pow_succ]
      linear_combination hj + hj' + (2 : ℤ) ^ (s + 4) * hV j
    · intro j
      dsimp only
      have t := hv j
      omega

-- Sum the lifted differences along a positive or negative number of strides.
private theorem strides (T : ℤ → ℤ) (h : Rec T) (s : ℕ) (j u : ℤ) :
    ∃ y : ℤ, T (j + 32 * 2 ^ s * u) - T j = 2 ^ (s + 4) * y ∧
      128 ∣ 16 * y - u * (T (j + 32) - T j) := by
  obtain ⟨W, hw, he, hv⟩ := lift T h s
  let d : ℤ := 32 * 2 ^ s
  let x (i : ℤ) := j + d * i
  have step (i : ℤ) : T (x (i + 1)) - T (x i) = 2 ^ (s + 4) * W (x i) := by
    rw [show x (i + 1) = x i + d by unfold x; ring]
    exact he _
  have same (i : ℤ) : 128 ∣ 16 * W (x i) - (T (j + 32) - T j) := by
    have e := translate W hw j (2 ^ s * i)
    rw [← mul_assoc] at e
    change 16 ∣ W (x i) - W j at e
    have t := hv j
    omega
  change ∃ y : ℤ, T (x u) - T j = _ ∧ _
  induction u using Int.induction_on with
  | zero => exact ⟨0, by simp [x], by simp⟩
  | succ i ih =>
    obtain ⟨y, hy, ht⟩ := ih
    refine ⟨y + W (x i), ?_, ?_⟩
    · linear_combination hy + step i
    · rw [add_mul, one_mul]
      have := same i
      omega
  | pred i ih =>
    obtain ⟨y, hy, ht⟩ := ih
    refine ⟨y - W (x (-↑i - 1)), ?_, ?_⟩
    · have t := step (-↑i - 1)
      rw [sub_add_cancel] at t
      linear_combination hy - t
    · rw [sub_mul, one_mul]
      have := same (-↑i - 1)
      omega

-- Representatives with value zero allow the lifted difference to give the value itself.
set_option maxRecDepth 8192 in
private theorem representatives : ∀ i : Fin 32, 16 ∣ tribonacciInt i.val →
    ∃ j ∈ ([-17, -4, -1, 0] : List ℤ), (i.val : ℤ) % 32 = j % 32 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem nonzero_slopes : ∀ j ∈ ([-17, -4, -1, 0] : List ℤ),
    ¬ (128 : ℤ) ∣ tribonacciInt (j + 32) := by
  decide +kernel

private theorem eight_not_dvd_quotient (j : ℤ) (hj : j ∈ ([-17, -4, -1, 0] : List ℤ))
    (u y : ℤ) (odd : ¬ (2 : ℤ) ∣ u) (hmod : 128 ∣ 16 * y - u * tribonacciInt (j + 32)) :
    ¬ (8 : ℤ) ∣ y := by
  have cop : IsCoprime u 2 := ⟨1, -(u / 2), by omega⟩
  have co : IsCoprime 128 u := (cop.pow_right (n := 7)).symm
  intro hy
  apply nonzero_slopes j hj
  apply co.dvd_of_dvd_mul_left
  omega

private theorem valuation_bound (n : ℤ) (hn : 6000 < n.natAbs) :
    2 ^ (tribonacciInt n).natAbs.factorization 2 ≤ 2 * (n.natAbs + 17) := by
  let V := (tribonacciInt n).natAbs.factorization 2
  have hd : (2 : ℤ) ^ V ∣ tribonacciInt n := by
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_pow]
    exact Nat.ordProj_dvd _ _
  by_cases hv : V < 4
  · exact (Nat.pow_le_pow_right (by decide : 0 < 2) hv.le).trans (by norm_num; omega)
  have h16 : (16 : ℤ) ∣ tribonacciInt n :=
    (pow_dvd_pow 2 (by omega : 4 ≤ V)).trans hd
  let i : Fin 32 := ⟨(n % 32).toNat, by omega⟩
  have hi : n = i.val + 32 * (n / 32) := by
    change n = ((n % 32).toNat : ℤ) + 32 * (n / 32)
    omega
  have hrec : Rec tribonacciInt := tribonacciInt_add_three
  have ht := translate _ hrec i.val (n / 32)
  rw [← hi] at ht
  obtain ⟨j, hj, he⟩ := representatives i (by omega)
  have hzero : tribonacciInt j = 0 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl <;> decide +kernel
  have hj' : j.natAbs ≤ 17 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    omega
  have h32 : (32 : ℤ) ∣ n - j := by omega
  obtain ⟨r, hr⟩ := h32
  have hr0 : r ≠ 0 := by omega
  let s := padicValInt 2 r
  obtain ⟨u, hu⟩ := padicValInt_dvd (p := 2) r
  change r = 2 ^ s * u at hu
  have odd : ¬ (2 : ℤ) ∣ u := by
    rintro ⟨t, ht⟩
    have dvd : (2 : ℤ) ^ (s + 1) ∣ r := ⟨t, by rw [hu, ht, pow_succ, mul_assoc]⟩
    have hle := ((padicValInt_dvd_iff_of_ne_one (p := 2) (by decide) _ _).mp dvd).resolve_left hr0
    exact (Nat.not_succ_le_self s) hle
  have en : j + 32 * 2 ^ s * u = n := by linear_combination -32 * hu - hr
  obtain ⟨y, hy, hmod⟩ := strides _ hrec s j u
  rw [en, hzero, sub_zero] at hy
  rw [hzero, sub_zero] at hmod
  have ny := eight_not_dvd_quotient j hj u y odd hmod
  have hv' : V ≤ s + 6 := by
    by_contra! h
    obtain ⟨z, hz⟩ := (pow_dvd_pow 2 (by omega : s + 4 + 3 ≤ V)).trans hd
    rw [hy, pow_add _ (s + 4), mul_assoc] at hz
    exact ny ⟨z, mul_left_cancel₀ (by positivity : (2 : ℤ) ^ (s + 4) ≠ 0) hz⟩
  have hr' : 2 ^ s ≤ r.natAbs := by
    apply Nat.le_of_dvd (Int.natAbs_pos.mpr hr0)
    rw [← show (2 : ℤ).natAbs ^ s = 2 ^ s by rfl, ← Int.natAbs_pow, Int.natAbs_dvd_natAbs]
    exact ⟨u, hu⟩
  have he' := Int.natAbs_sub_le n j
  rw [hr, Int.natAbs_mul, show (32 : ℤ).natAbs = 32 by rfl] at he'
  apply (Nat.pow_le_pow_right (by decide : 0 < 2) hv').trans
  rw [pow_add]
  omega

/-! ## Size comparison outside the finite range -/

private theorem log_limits {N : ℝ} (hN : 6000 < N) :
    8 < log N ∧ 6 * log N ≤ N ∧ 6 * log N ^ 2 < N / 10 := by
  have hn : 0 < N := by linarith
  have lo : 8 < log N := by
    rw [← exp_lt_exp, exp_log hn]
    rw [show (8 : ℝ) = ↑(8 : ℕ) * (1 : ℝ) by norm_num, exp_nat_mul]
    exact (pow_le_pow_left₀ (exp_pos 1).le (show exp 1 ≤ 2.72 by linarith [exp_one_lt_d9]) 8)
      |>.trans_lt (by linarith)
  have hi : log 6000 < 9 := by
    rw [← exp_lt_exp, exp_log (by norm_num)]
    rw [show (9 : ℝ) = ↑(9 : ℕ) * (1 : ℝ) by norm_num, exp_nat_mul]
    exact lt_of_lt_of_le (by norm_num : (6000 : ℝ) < 2.7 ^ 9)
      (pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) 9)
  let t := √(N / 6000)
  have ht : 1 ≤ t := Real.one_le_sqrt.mpr (by linarith)
  have en : 6000 * t ^ 2 = N := by
    unfold t
    rw [Real.sq_sqrt (by positivity)]
    ring
  have ub : log N ≤ 9 * t := by
    have pt : 0 < t := by linarith
    have hlog : log N = log 6000 + 2 * log t := by
      rw [← en, log_mul (by norm_num) (by positivity), log_pow]
      norm_num
    linarith [log_le_sub_one_of_pos pt]
  have h1 := pow_le_pow_left₀ (show 0 ≤ log N by linarith) ub 2
  exact ⟨lo, by nlinarith, by nlinarith⟩

private theorem log_upper {A N : ℕ} (ha : Admissible A) (hn : 6000 < N)
    (hv : 2 ^ A.factorization 2 ≤ 2 * (N + 17)) : log A < (N : ℝ) / 10 := by
  let V := A.factorization 2
  have hn' : (6000 : ℝ) < N := by exact_mod_cast hn
  obtain ⟨hl, hl', hl''⟩ := log_limits hn'
  have pn : 0 < (N : ℝ) := by linarith
  have ve : (V : ℝ) ≤ 2 * log N := by
    have e : (2 : ℝ) ^ V ≤ 2 ^ 2 * N := by
      exact_mod_cast (show 2 ^ V ≤ 2 ^ 2 * N by unfold V; omega)
    have t := log_le_log (by positivity) e
    rw [log_mul (by positivity) pn.ne', log_pow, log_pow] at t
    push_cast at t
    nlinarith [log_two_gt_d9, log_two_lt_d9, Nat.cast_nonneg (α := ℝ) V]
  have small : 3 * V ≤ N := by
    exact_mod_cast (show (3 : ℝ) * V ≤ N by linarith)
  have bound : A ≤ N ^ (3 * V) :=
    (Nat.le_of_dvd (Nat.factorial_pos _) ha.size).trans
      ((Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left small _))
  have t := log_le_log (by exact_mod_cast ha.pos : 0 < (A : ℝ))
    (show (A : ℝ) ≤ (N : ℝ) ^ (3 * V) by exact_mod_cast bound)
  rw [log_pow] at t
  push_cast at t
  nlinarith [mul_le_mul_of_nonneg_right ve (show 0 ≤ log N by linarith)]

private theorem positive_growth (r : ℕ) :
    0 ≤ tribonacciInt (2 * r) ∧ (2 : ℤ) ^ r ≤ tribonacciInt (2 * r + 1) ∧
      (2 : ℤ) ^ r ≤ tribonacciInt (2 * r + 2) := by
  induction r with
  | zero => decide
  | succ r ih =>
    have e := tribonacciInt_add_three (2 * r)
    have e' := tribonacciInt_add_three (2 * r + 1)
    rw [show 2 * (r : ℤ) + 1 + 3 = 2 * r + 4 by ring,
      show 2 * (r : ℤ) + 1 + 2 = 2 * r + 3 by ring,
      show 2 * (r : ℤ) + 1 + 1 = 2 * r + 2 by ring] at e'
    rw [Nat.cast_succ, mul_add, mul_one, add_assoc, add_assoc, pow_succ]
    norm_num
    have := pow_pos (by decide : (0 : ℤ) < 2) r
    omega

private theorem positive_lower (n : ℤ) (hn : 6000 < n) :
    (n.natAbs : ℝ) / 10 < log (tribonacciInt n).natAbs := by
  let r := ((n - 1) / 2).toNat
  obtain ⟨_, h, h'⟩ := positive_growth r
  have he : n = 2 * (r : ℤ) + 1 ∨ n = 2 * (r : ℤ) + 2 := by unfold r; omega
  have hg : (2 : ℤ) ^ r ≤ tribonacciInt n := by
    rcases he with e | e
    · rwa [e]
    · rwa [e]
  have hcast : (2 : ℝ) ^ r ≤ (tribonacciInt n).natAbs := by
    exact_mod_cast (hg.trans Int.le_natAbs : (2 : ℤ) ^ r ≤ ((tribonacciInt n).natAbs : ℤ))
  have he' : (n.natAbs : ℝ) ≤ 2 * r + 2 := by
    exact_mod_cast (show n.natAbs ≤ 2 * r + 2 by omega)
  have hr : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  apply lt_of_lt_of_le _ (log_le_log (by positivity) hcast)
  rw [log_pow]
  nlinarith [log_two_gt_d9]

open scoped ComplexConjugate

-- We keep the coordinates so the same roots can be used for the integer certificate.
private structure Roots where
  a : ℝ
  w : ℝ
  b : ℂ
  ha : 9 / 5 < a
  ha' : a < 2
  root : a ^ 3 = a ^ 2 + a + 1
  hw : 1 / 2 < w
  square : 4 * w ^ 2 = 3 * a ^ 2 - 2 * a - 5
  hb : b = ⟨(1 - a) / 2, w⟩

private theorem roots_exist : Nonempty Roots := by
  let f (x : ℝ) := x ^ 3 - (x ^ 2 + x + 1)
  obtain ⟨a, ⟨ha, ha'⟩, he⟩ := intermediate_value_Ioo (f := f) (by norm_num : (9 : ℝ) / 5 ≤ 2)
    (by unfold f; fun_prop) (show (0 : ℝ) ∈ Set.Ioo (f (9 / 5)) (f 2) by norm_num [f])
  let v := 3 * a ^ 2 - 2 * a - 5
  have hv : 1 < v := by unfold v; nlinarith
  have hw := Real.sq_sqrt (show 0 ≤ v by linarith)
  have hp := Real.sqrt_nonneg v
  refine ⟨a, √v / 2, ⟨(1 - a) / 2, √v / 2⟩, ha, ha', sub_eq_zero.mp he, ?_, ?_, rfl⟩
  · nlinarith
  · change 4 * (√v / 2) ^ 2 = v
    linarith

namespace Roots
variable (R : Roots)

private theorem a_one : 1 < R.a := by linarith [R.ha]

private theorem real_eq : (R.a : ℂ) ^ 3 = (R.a : ℂ) ^ 2 + R.a + 1 := by
  exact_mod_cast R.root

private theorem sum : (R.a : ℂ) + R.b + conj R.b = 1 := by
  rw [R.hb]
  apply Complex.ext <;> simp; ring

private theorem prod : R.b * conj R.b = (R.a : ℂ) ^ 2 - R.a - 1 := by
  rw [Complex.mul_conj]
  have e : Complex.normSq R.b = R.a ^ 2 - R.a - 1 := by
    rw [R.hb, Complex.normSq_apply]
    dsimp
    linarith [R.square]
  rw [e]
  push_cast
  rfl

private theorem complex_eq : R.b ^ 3 = R.b ^ 2 + R.b + 1 := by
  have hb : R.b ^ 2 + (R.a - 1 : ℂ) * R.b + (R.a ^ 2 - R.a - 1 : ℂ) = 0 := by
    linear_combination R.b * R.sum - R.prod
  linear_combination (R.b - R.a) * hb + R.real_eq

private theorem conj_eq : conj R.b ^ 3 = conj R.b ^ 2 + conj R.b + 1 := by
  simpa only [map_pow, map_add, map_one] using congrArg (conj : ℂ → ℂ) R.complex_eq

private theorem norm_prod : ‖R.b‖ ^ 2 * R.a = 1 := by
  have e := R.prod
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at e
  have t : ‖R.b‖ ^ 2 = R.a ^ 2 - R.a - 1 := by exact_mod_cast e
  rw [t]
  linear_combination R.root

private theorem norm_bounds : 1 / 2 < ‖R.b‖ ∧ ‖R.b‖ < 1 := by
  have h : 1 / 2 < ‖R.b‖ ^ 2 ∧ ‖R.b‖ ^ 2 < 1 := by
    have hp : 0 < ‖R.b‖ ^ 2 := by
      by_contra! h
      nlinarith [R.norm_prod, R.a_one]
    constructor <;> nlinarith [R.ha', R.a_one, R.norm_prod]
  constructor <;> nlinarith [norm_nonneg R.b]

private theorem inv_norm_b : ‖R.b‖⁻¹ = √R.a := by
  rw [← Real.sqrt_sq (inv_nonneg.mpr (norm_nonneg R.b)), inv_pow]
  congr 1
  exact inv_eq_of_mul_eq_one_right R.norm_prod

private theorem dist : 1 < ‖(R.a : ℂ) - R.b‖ ∧ ‖(R.a : ℂ) - R.b‖ < 3 := by
  constructor
  · apply lt_of_lt_of_le _ (Complex.abs_re_le_norm _)
    apply lt_abs.mpr
    left
    rw [R.hb, Complex.sub_re, Complex.ofReal_re]
    dsimp
    linarith [R.ha]
  · apply (norm_sub_le _ _).trans_lt
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [R.a_one] : 0 < R.a)]
    linarith [R.norm_bounds.2, R.ha']

private theorem dist_conj : ‖(R.a : ℂ) - conj R.b‖ = ‖(R.a : ℂ) - R.b‖ := by
  simpa only [map_sub, Complex.conj_ofReal] using Complex.norm_conj ((R.a : ℂ) - R.b)

private theorem distinct : R.b ≠ conj R.b := by
  intro h
  have u := congrArg Complex.im h
  rw [Complex.conj_im, R.hb] at u
  dsimp at u
  linarith [R.hw]

private theorem unit₁ : ‖conj R.b / R.b‖ = 1 := by
  rw [norm_div, Complex.norm_conj, div_self (by linarith [R.norm_bounds.1] : ‖R.b‖ ≠ 0)]

private theorem unit₂ : ‖(conj R.b - R.a) / (R.b - R.a)‖ = 1 := by
  rw [norm_div, norm_sub_rev, norm_sub_rev R.b, R.dist_conj,
    div_self (by linarith [R.dist.1] : ‖(R.a : ℂ) - R.b‖ ≠ 0)]

end Roots

/-! ## The formula in terms of the three roots -/

-- Clear the three denominators at once by multiplying by the Vandermonde product.
private theorem binet {a b c : ℂ}
    (ha : a ^ 3 = a ^ 2 + a + 1) (hb : b ^ 3 = b ^ 2 + b + 1) (hc : c ^ 3 = c ^ 2 + c + 1)
    (hs : a + b + c = 1) (n : ℤ) :
    (tribonacciInt n : ℂ) * ((a - b) * (a - c) * (b - c)) =
      (b - c) * a ^ (n + 1) + (c - a) * b ^ (n + 1) + (a - b) * c ^ (n + 1) := by
  have root (x : ℂ) (hx : x ^ 3 = x ^ 2 + x + 1) (j : ℤ) :
      x ^ (j + 3 + 1) = x ^ (j + 2 + 1) + x ^ (j + 1 + 1) + x ^ (j + 1) := by
    have hn : x ≠ 0 := by rintro rfl; norm_num at hx
    rw [show j + 3 + 1 = j + 1 + 3 by ring, show j + 2 + 1 = j + 1 + 2 by ring,
      zpow_add₀ hn (j + 1) 3, zpow_add₀ hn (j + 1) 2, zpow_add₀ hn (j + 1) 1]
    norm_num
    linear_combination x ^ (j + 1) * hx
  refine recurrence_ext
    (fun j => (tribonacciInt j : ℂ) * ((a - b) * (a - c) * (b - c)))
    (fun j => (b - c) * a ^ (j + 1) + (c - a) * b ^ (j + 1) + (a - b) * c ^ (j + 1))
    ?_ ?_ ?_ ?_ ?_ n
  · intro j
    rw [tribonacciInt_add_three, Int.cast_add, Int.cast_add, add_mul, add_mul]
  · intro j
    rw [root a ha, root b hb, root c hc]
    ring
  · norm_num [tribonacciInt_zero]
    ring
  · norm_num [tribonacciInt_one]
    ring
  · norm_num [tribonacciInt_two]
    linear_combination -((a - b) * (a - c) * (b - c)) * hs

private theorem pair_identity {a b c : ℂ}
    (ha : a ^ 3 = a ^ 2 + a + 1) (hb : b ^ 3 = b ^ 2 + b + 1) (hc : c ^ 3 = c ^ 2 + c + 1)
    (hs : a + b + c = 1) (hab : a ≠ b) (hac : a ≠ c)
    (r : ℕ) :
    ((tribonacciInt (-↑r - 1) : ℂ) - (a ^ r)⁻¹ / ((a - b) * (a - c))) *
      ((a - c) * (b - c)) =
        (c ^ r)⁻¹ * (1 - (c / b) ^ r * ((c - a) / (b - a))) := by
  have h := binet ha hb hc hs (-↑r - 1)
  rw [sub_add_cancel, zpow_neg, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, zpow_natCast] at h
  have b0 : b ≠ 0 := by rintro rfl; norm_num at hb
  have c0 : c ≠ 0 := by rintro rfl; norm_num at hc
  have dab := sub_ne_zero.mpr hab
  have dac := sub_ne_zero.mpr hac
  rw [div_pow, show (c - a) / (b - a) = (a - c) / (a - b) by rw [← neg_div_neg_eq]; ring_nf]
  apply mul_left_cancel₀ dab
  calc
    _ = (tribonacciInt (-↑r - 1) : ℂ) * ((a - b) * (a - c) * (b - c)) -
        (b - c) * (a ^ r)⁻¹ := by
      rw [sub_mul (tribonacciInt (-↑r - 1) : ℂ), mul_sub]
      congr 1
      · ring
      · field_simp
    _ = _ := by rw [h]; field_simp; ring

namespace Roots
variable (R : Roots)

private noncomputable def gap (r : ℕ) : ℂ :=
  (conj R.b / R.b) ^ r * ((conj R.b - R.a) / (R.b - R.a)) - 1

-- The term from the real root is smaller in norm than any nonzero integer.
private theorem pair_bound (r : ℕ) (hp : 0 < (tribonacciInt (-↑r - 1)).natAbs) :
    R.gap r ≠ 0 ∧
    (√R.a) ^ r * ‖R.gap r‖ ≤ 6 * ((tribonacciInt (-↑r - 1)).natAbs + 1 : ℝ) := by
  let a := (R.a : ℂ)
  let b := R.b
  let c := conj b
  let t := (tribonacciInt (-↑r - 1) : ℂ)
  let d := (a ^ r)⁻¹ / ((a - b) * (a - c))
  have ht : ‖t‖ = ((tribonacciInt (-↑r - 1)).natAbs : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs, Complex.norm_intCast]
  have hab : 1 < ‖a - b‖ := R.dist.1
  have hac : 1 < ‖a - c‖ := R.dist_conj.symm ▸ R.dist.1
  have nab : a ≠ b := sub_ne_zero.mp (norm_pos_iff.mp (by linarith : 0 < ‖a - b‖))
  have nac : a ≠ c := sub_ne_zero.mp (norm_pos_iff.mp (by linarith : 0 < ‖a - c‖))
  have hd : ‖d‖ < 1 := by
    have na : 1 < ‖a‖ := by
      rw [show a = (R.a : ℂ) by rfl, Complex.norm_real, Real.norm_eq_abs]
      exact lt_abs.mpr (Or.inl R.a_one)
    have hn := one_le_pow₀ (n := r) na.le
    have hh := one_lt_mul_of_lt_of_le hab hac.le
    unfold d
    rw [norm_div, norm_inv, norm_pow, norm_mul,
      div_lt_iff₀ (by linarith : 0 < ‖a - b‖ * ‖a - c‖), one_mul]
    exact lt_of_le_of_lt (inv_le_one_of_one_le₀ hn) hh
  have e : (t - d) * ((a - c) * (b - c)) = (c ^ r)⁻¹ * -R.gap r := by
    unfold gap
    rw [neg_sub]
    exact pair_identity R.real_eq R.complex_eq R.conj_eq R.sum nab nac r
  constructor
  · intro he
    rw [he, neg_zero, mul_zero] at e
    have hne : (a - c) * (b - c) ≠ 0 :=
      mul_ne_zero (sub_ne_zero.mpr nac) (sub_ne_zero.mpr R.distinct)
    have eq : t = d := sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right hne)
    have h1 : (1 : ℝ) ≤ (tribonacciInt (-↑r - 1)).natAbs := by exact_mod_cast hp
    rw [← eq, ht] at hd
    exact hd.not_ge h1
  · have hn : ‖c‖⁻¹ = √R.a := by rw [Complex.norm_conj]; exact R.inv_norm_b
    have eq := congrArg norm e
    rw [norm_mul, norm_mul, norm_mul, norm_inv, norm_pow, ← inv_pow, hn, norm_neg] at eq
    have ac : ‖a - c‖ ≤ 3 := R.dist_conj.trans_le R.dist.2.le
    have bc : ‖b - c‖ ≤ 2 := by
      apply (norm_sub_le _ _).trans
      rw [Complex.norm_conj]
      exact (add_le_add R.norm_bounds.2.le R.norm_bounds.2.le).trans (by norm_num)
    have he : ‖a - c‖ * ‖b - c‖ ≤ 6 :=
      (mul_le_mul ac bc (norm_nonneg _) (by norm_num)).trans (by norm_num)
    rw [← eq, ← ht, mul_comm (6 : ℝ)]
    exact mul_le_mul ((norm_sub_le _ _).trans (add_le_add le_rfl hd.le)) he
      (by positivity) (by positivity)

end Roots

/-! ## A lower bound for the distance of the conjugate powers -/

section
open PerrinNegSq
open scoped ComplexConjugate

-- The root coordinates and the two ratios, rounded on the grid with denominator 2^1024.
private def qa : ℤ :=
  3306473172891682395455116968645292398482293332167093740945710786339890 * 10 ^ 239 +
    5928974745728194331869120218251129377890030648423916538497528541070543 * 10 ^ 169 +
    1682830431037808340866011469455233217942715887932343838119803164910427 * 10 ^ 99 +
    5345021123683764154816106844648348340091508359306867345751032454559589 * 10 ^ 29 +
    7511792175429558485063486613
private def qw : ℤ :=
  1089924681626449709990818623924523209323421516493737654481869483056643 * 10 ^ 239 +
    8307321578412701704560869619901487177829365803563930422852090798984763 * 10 ^ 169 +
    2544682075561837165509236161368134635271951759548261574703397748897221 * 10 ^ 99 +
    8099480112138486715609786840391285669950758888196406347445361230212067 * 10 ^ 29 +
    66093226224039293693388825077
private def xb : CBall := ⟨
  -(6331495512247828179525701032580904430996310599869476446260268980165391 * 10 ^ 238 +
    3074282096357710324354203934084602638186759415426954026024081852480117 * 10 ^ 168 +
    1169413435315917868374143477564943024008505126755459572068930794150781 * 10 ^ 98 +
    1839509429885936424818738609055657648059601905165378491341511526472354 * 10 ^ 28 +
    319432122935081171486687918),
  1682504755688659813929720220597775619665859773566505025284676328911878 * 10 ^ 239 +
    2338714902929074405576532535270281021987663756098517024740028075932391 * 10 ^ 169 +
    7730556998261258965846569632825186871277395394888992498964499338994276 * 10 ^ 99 +
    3048050745112559535631866475665311113157453027593715539535301873143963 * 10 ^ 29 +
    42227257405360869030576398480, 200⟩
private def zb : CBall := ⟨
  1556095879922521534817478240533211686970363921015066508877059465797228 * 10 ^ 239 +
    460484098175579088506753180345965762446771643555263186085047108776369 * 10 ^ 169 +
    7240483763387580001157234331680988563628110690873814948611093593316578 * 10 ^ 99 +
    4691038127401906692501443348546419007413270785345131464908456154018658 * 10 ^ 29 +
    74725230542108215469774856730,
  9001478876380559340116856249453552404457051919526655122300799206958663 * 10 ^ 238 +
    7223785671547709589439295071817197394673183428252864458901749791303439 * 10 ^ 168 +
    3745420730095278177207079980480770446403286756637836976679072244031333 * 10 ^ 98 +
    3413054345109928107334480623583482938015785979983116407032677643944643 * 10 ^ 28 +
    4079549411648546628030666701, 200⟩
private def q : ℕ := 5683638918011138862560022503663397495913545217927

private def qr : ℤ := ((scale : ℤ) - qa) / 2

-- The residual after multiplying the proposed ratio by the rounded denominator.
private def residual (X : CBall) (u : ℤ) : Prop :=
  X.rad = 200 ∧ l1 X.re X.im ≤ 2 * scale ∧
    l1 (X.re * u - X.im * qw - u * scale) (X.re * qw + X.im * u + qw * scale) ≤ 4 * scale

private theorem precision :
    residual xb qr ∧ residual zb (qr - qa) ∧ q < 2 ^ 400 ∧ q ≤ 10 ^ 60 ∧
    ((CBall.ofInt 1).mul (xb.pow q)).distOneUpper * 10 ^ 38 ≤ scale ∧
    ((CBall.ofInt (-1)).mul (zb.pow q)).distOneUpper * 2 ≤ scale := by
  unfold residual
  decide +kernel

private noncomputable def grid (u : ℤ) : ℂ := ⟨u / scale, qw / scale⟩

private theorem ratio {X : CBall} {u : ℤ} {b : ℂ} (hx : residual X u)
    (hb : ‖b - grid u‖ ≤ 8 / (scale : ℝ)) (h : 1 / 2 ≤ ‖b‖) :
    2 * ‖conj b / b - X.center‖ ≤ X.rad / (scale : ℝ) := by
  obtain ⟨hr, hs, hd⟩ := hx
  have p := scale_pos
  have hc : ‖X.center‖ ≤ 2 := by
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    have hu : |(X.re : ℝ)| + |(X.im : ℝ)| ≤ 2 * scale := by
      unfold l1 at hs
      have t := (Nat.cast_le (α := ℝ)).mpr hs
      simp only [Nat.cast_add, Nat.cast_natAbs, Int.cast_abs] at t
      push_cast at t
      exact t
    simp only [CBall.center, abs_div, abs_of_pos p, ← add_div]
    exact (div_le_iff₀ p).mpr hu
  have he : ‖X.center * grid u - conj (grid u)‖ ≤ 4 / (scale : ℝ) := by
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    have hu : |(X.re : ℝ) * u - X.im * qw - u * scale| +
        |(X.re : ℝ) * qw + X.im * u + qw * scale| ≤ 4 * scale := by
      unfold l1 at hd
      have t := (Nat.cast_le (α := ℝ)).mpr hd
      simp only [Nat.cast_add, Nat.cast_natAbs, Int.cast_abs] at t
      push_cast at t
      exact t
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, CBall.center, grid]
    rw [show (X.re : ℝ) / scale * (u / scale) - X.im / scale * (qw / scale) - u / scale =
      (X.re * (u : ℝ) - X.im * qw - u * scale) / scale ^ 2 by field_simp,
      show (X.re : ℝ) / scale * (qw / scale) + X.im / scale * (u / scale) - -(qw / scale) =
      (X.re * (qw : ℝ) + X.im * u + qw * scale) / scale ^ 2 by field_simp; ring,
      abs_div, abs_div, ← add_div, abs_of_pos (sq_pos_of_pos p)]
    exact (div_le_div_of_nonneg_right hu (sq_nonneg _)).trans (by field_simp; norm_num)
  have hp : 0 < ‖b‖ := by linarith
  have hn := norm_pos_iff.mp hp
  have ht : ‖X.center * b - conj b‖ ≤ 28 / (scale : ℝ) := by
    rw [show X.center * b - conj b = X.center * (b - grid u) +
      (X.center * grid u - conj (grid u)) - conj (b - grid u) by rw [map_sub]; ring]
    apply (norm_sub_le _ _).trans
    apply (add_le_add_left (norm_add_le _ _) _).trans
    rw [norm_mul, Complex.norm_conj]
    have hh := mul_le_mul hc hb (norm_nonneg _) (by norm_num)
    exact (add_le_add (add_le_add hh he) hb).trans (by ring_nf; exact le_rfl)
  have ht' : ‖conj b / b - X.center‖ ≤ 56 / (scale : ℝ) := by
    apply (mul_le_mul_iff_left₀ hp).mp
    rw [← norm_mul, sub_mul, div_mul_cancel₀ _ hn, norm_sub_rev]
    exact ht.trans ((by ring_nf; exact le_rfl : (28 : ℝ) / scale ≤ 56 / scale * (1 / 2)).trans
      (mul_le_mul_of_nonneg_left h (by positivity)))
  rw [hr]
  push_cast
  apply (mul_le_mul_of_nonneg_left ht' (by norm_num : (0 : ℝ) ≤ 2)).trans
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by norm_num) p.le

-- The cubic and the quadratic for the imaginary part change sign inside
-- these integer intervals after scaling by the common denominator.
private theorem brackets :
    let s : ℤ := scale
    s ≤ qa - 1 ∧ qa + 1 ≤ 2 * s ∧ 4 ≤ qw ∧
    (qa - 1)^3 - (qa - 1)^2*s - (qa - 1)*s^2 - s^3 < 0 ∧
    0 < (qa + 1)^3 - (qa + 1)^2*s - (qa + 1)*s^2 - s^3 ∧
    4*(qw - 4)^2 < 3*(qa - 1)^2 - 2*(qa - 1)*s - 5*s^2 ∧
    3*(qa + 1)^2 - 2*(qa + 1)*s - 5*s^2 < 4*(qw + 4)^2 := by
  decide +kernel

private theorem root_grid (a w : ℝ) (ha : 1 < a) (he : a ^ 3 = a ^ 2 + a + 1)
    (hw : 0 < w) (hw2 : 4 * w ^ 2 = 3 * a ^ 2 - 2 * a - 5) :
    let b : ℂ := ⟨(1 - a) / 2, w⟩
    ‖b - grid qr‖ ≤ 8 / (scale : ℝ) ∧ ‖b - a - grid (qr - qa)‖ ≤ 8 / (scale : ℝ) := by
  have hs := scale_pos
  obtain ⟨hlo, _, hwi, hlc, huc, hls, hus⟩ := brackets
  have hl : (scale : ℝ) ≤ (qa : ℝ) - 1 := by exact_mod_cast hlo
  have hl' : 4 ≤ (qw : ℝ) := by exact_mod_cast hwi
  have f (t : ℝ) (ht : (scale : ℝ) ≤ t) :
      0 < (a * scale) ^ 2 + a * scale * t + t ^ 2 - (a * scale + t) * scale - scale ^ 2 := by
    have E : 0 < a * scale - (scale : ℝ) := by nlinarith
    nlinarith [mul_pos E hs, mul_nonneg E.le (sub_nonneg.mpr ht),
      mul_nonneg hs.le (sub_nonneg.mpr ht), sq_nonneg (a * scale - scale), sq_nonneg (t - scale)]
  have cub : (a * scale) ^ 3 - (a * scale) ^ 2 * scale - a * scale * scale ^ 2 -
      (scale : ℝ) ^ 3 = 0 := by
    linear_combination (scale : ℝ) ^ 3 * he
  have l : (qa : ℝ) - 1 < a * scale := by
    have h : ((qa : ℝ) - 1)^3 - ((qa : ℝ) - 1)^2 * scale - ((qa : ℝ) - 1) * scale^2 -
        (scale : ℝ)^3 < 0 := by exact_mod_cast hlc
    by_contra! e
    have t := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr e) (f _ hl).le
    linarith
  have u : a * scale < (qa : ℝ) + 1 := by
    have h : 0 < ((qa : ℝ) + 1)^3 - ((qa : ℝ) + 1)^2 * scale - ((qa : ℝ) + 1) * scale^2 -
        (scale : ℝ)^3 := by exact_mod_cast huc
    by_contra! e
    have t := mul_nonneg (sub_nonneg.mpr e) (f ((qa : ℝ) + 1) (by linarith)).le
    linarith
  have sq : 4 * (w * scale)^2 = 3 * (a * scale)^2 - 2 * (a * scale) * scale -
      5 * (scale : ℝ)^2 := by
    linear_combination (scale : ℝ)^2 * hw2
  have fw (x y : ℝ) (h : (scale : ℝ) ≤ x) (h' : x ≤ y) :
      3 * x ^ 2 - 2 * x * scale ≤ 3 * y ^ 2 - 2 * y * scale := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h') (show 0 ≤ 3 * (x + y) - 2 * scale by linarith)]
  have low : (qw : ℝ) - 4 ≤ w * scale := by
    have el : 4 * ((qw : ℝ) - 4)^2 < 3 * ((qa : ℝ) - 1)^2 - 2 * ((qa : ℝ) - 1) * scale -
        5 * (scale : ℝ)^2 := by exact_mod_cast hls
    have t := fw _ _ hl l.le
    nlinarith [mul_pos hw hs]
  have high : w * scale ≤ (qw : ℝ) + 4 := by
    have eu : 3 * ((qa : ℝ) + 1)^2 - 2 * ((qa : ℝ) + 1) * scale -
        5 * (scale : ℝ)^2 < 4 * ((qw : ℝ) + 4)^2 := by exact_mod_cast hus
    have t := fw _ _ (hl.trans l.le) u.le
    nlinarith [mul_pos hw hs]
  have nearw : |w - (qw : ℝ) / scale| ≤ 4 / (scale : ℝ) := by
    apply abs_le.mpr
    constructor <;> field_simp <;> linarith
  have i1 : (scale : ℝ) - qa - 1 ≤ 2 * (qr : ℝ) := by
    exact_mod_cast (show (scale : ℤ) - qa - 1 ≤ 2 * qr by unfold qr; omega)
  have i2 : 2 * (qr : ℝ) ≤ scale - (qa : ℝ) := by
    exact_mod_cast (show 2 * qr ≤ (scale : ℤ) - qa by unfold qr; omega)
  constructor <;> apply (Complex.norm_le_abs_re_add_abs_im _).trans <;>
    simp only [grid, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      Int.cast_sub, sub_zero] <;>
    rw [show (8 : ℝ) / scale = 4 / scale + 4 / scale by ring] <;>
    apply add_le_add _ nearw <;> apply abs_le.mpr <;> constructor <;> field_simp <;> linarith

private theorem medium_separation {a w : ℝ} (ha : 1 < a) (he : a ^ 3 = a ^ 2 + a + 1)
    (hw : 0 < w) (hw2 : 4 * w ^ 2 = 3 * a ^ 2 - 2 * a - 5)
    {b : ℂ} (hb : b = ⟨(1 - a) / 2, w⟩) (hb' : 1 / 2 ≤ ‖b‖) (hd : 1 / 2 ≤ ‖b - a‖)
    (hx : ‖conj b / b‖ = 1) (hz : ‖(conj b - a) / (b - a)‖ = 1)
    (n : ℕ) (hn : n ≤ 10 ^ 30) :
    1 / (10 : ℝ) ^ 61 ≤ ‖(conj b / b) ^ n * ((conj b - a) / (b - a)) - 1‖ := by
  let x := conj b / b
  let z := (conj b - a) / (b - a)
  obtain ⟨h1, h2, hq, hq', hxq, hzq⟩ := precision
  obtain ⟨m1, m2⟩ := root_grid a w ha he hw hw2
  rw [← hb] at m1 m2
  have p := scale_pos
  have u : ‖x ^ q - 1‖ ≤ 1 / (10 : ℝ) ^ 38 := by
    have v := CBall.norm_mul_pow_sub_one_le (ratio h1 m1 hb') 1 q hq
    norm_num only [Int.cast_one, one_mul] at v
    apply v.trans
    rw [div_le_div_iff₀ p (by norm_num), one_mul]
    exact_mod_cast hxq
  have wq : ‖-(z ^ q) - 1‖ ≤ 1 / 2 := by
    have v := CBall.norm_mul_pow_sub_one_le (ratio h2 m2 hd) (-1) q hq
    norm_num only [map_sub, Complex.conj_ofReal, Int.cast_neg, Int.cast_one, neg_one_mul] at v
    apply v.trans
    rw [div_le_div_iff₀ p (by norm_num), one_mul]
    exact_mod_cast hzq
  have a1 := norm_add_le (-(z ^ q) - 1) (z ^ q - 1)
  rw [show -(z ^ q) - 1 + (z ^ q - 1) = -(2 : ℂ) by ring, norm_neg] at a1
  norm_num at a1
  have unitPow {v : ℂ} (hv : ‖v‖ = 1) (m : ℕ) : ‖v ^ m - 1‖ ≤ m * ‖v - 1‖ := by
    simpa only [one_pow] using MathlibExt.Combinatorics.PrimeWalk.unit_pow_bound hv
      (norm_one (α := ℂ)) m
  change ‖x‖ = 1 at hx
  change ‖z‖ = 1 at hz
  have a2 := unitPow (v := x ^ q) (by rw [norm_pow, hx, one_pow]) n
  have a3 : ‖(x ^ q) ^ n - 1‖ ≤ (10 : ℝ) ^ 30 * (1 / 10 ^ 38) :=
    a2.trans (mul_le_mul (by exact_mod_cast hn) u (by positivity) (by positivity))
  have a4 := unitPow (v := x ^ n * z) (by rw [norm_mul, norm_pow, hx, hz, one_pow, one_mul]) q
  have a5 := dist_triangle (z ^ q) ((x ^ n * z) ^ q) (1 : ℂ)
  simp only [dist_eq_norm] at a5
  rw [show z ^ q - (x ^ n * z) ^ q = -(((x ^ q) ^ n - 1) * z ^ q) by
    rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm q]; ring,
    norm_neg, norm_mul, norm_pow z, hz, one_pow, mul_one] at a5
  have a6 := mul_le_mul_of_nonneg_right (show (q : ℝ) ≤ 10 ^ 60 by exact_mod_cast hq')
    (norm_nonneg (x ^ n * z - 1))
  change 1 / (10 : ℝ) ^ 61 ≤ ‖x ^ n * z - 1‖
  linarith only [a1, wq, a3, a4, a5, a6]

end

/-! ## The two-logarithm bound for large indices -/

section
open NumberField Height

variable {K : Type*} [Field K] [NumberField K]

-- The fourth-power identity reduces the degree on the right by one.
private theorem cubic_height (x : K) (e : x ^ 3 = x ^ 2 + x + 1) (hd : Module.finrank ℚ K ≤ 9) :
    Height.logHeight₁ x ≤ 18 := by
  have h : x ^ 4 = x ^ 3 + x ^ 3 - 1 := by linear_combination (x - 1) * e
  have w := Height.logHeight₁_sub_le (x ^ 3 + x ^ 3) (1 : K)
  have u := Height.logHeight₁_mul_le ((1 : K) + 1) (x ^ 3)
  rw [add_mul, one_mul] at u
  have a := Height.logHeight₁_add_le (1 : K) 1
  rw [← h, Height.logHeight₁_pow, Height.logHeight₁_one, NumberField.totalWeight_eq_finrank] at w
  rw [Height.logHeight₁_pow] at u
  rw [Height.logHeight₁_one, NumberField.totalWeight_eq_finrank] at a
  have g : (Module.finrank ℚ K : ℝ) ≤ 9 := by exact_mod_cast hd
  have t := mul_le_mul_of_nonneg_right g (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
  norm_num at u w a
  linarith [log_two_lt_d9]

private theorem ratio_height (x y z : K)
    (hx : x ^ 3 = x ^ 2 + x + 1) (hy : y ^ 3 = y ^ 2 + y + 1) (hz : z ^ 3 = z ^ 2 + z + 1)
    (hd : Module.finrank ℚ K ≤ 9) :
    Height.logHeight₁ (z / y) ≤ 100 ∧ Height.logHeight₁ ((z - x) / (y - x)) ≤ 100 := by
  have dv (u v : K) : Height.logHeight₁ (u / v) ≤ Height.logHeight₁ u + Height.logHeight₁ v := by
    rw [div_eq_mul_inv, ← Height.logHeight₁_inv v]
    exact Height.logHeight₁_mul_le _ _
  have h1 := cubic_height x hx hd
  have h2 := cubic_height y hy hd
  have h3 := cubic_height z hz hd
  have sub (u : K) (hu : Height.logHeight₁ u ≤ 18) : Height.logHeight₁ (u - x) ≤ 45 := by
    apply (Height.logHeight₁_sub_le _ _).trans
    rw [NumberField.totalWeight_eq_finrank]
    have g : (Module.finrank ℚ K : ℝ) ≤ 9 := by exact_mod_cast hd
    have t := mul_le_mul_of_nonneg_right g (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
    linarith [log_two_lt_d9]
  exact ⟨(dv z y).trans (by linarith),
    (dv (z - x) (y - x)).trans (by linarith [sub z h3, sub y h2])⟩

private theorem large_separation (f : K →+* ℂ) (x y z : K)
    (hx : x ^ 3 = x ^ 2 + x + 1) (hy : y ^ 3 = y ^ 2 + y + 1) (hz : z ^ 3 = z ^ 2 + z + 1)
    (hd : Module.finrank ℚ K ≤ 9) (hn1 : ‖f (z / y)‖ = 1) (hn2 : ‖f ((z - x) / (y - x))‖ = 1)
    (n : ℕ) (hn : 10 ^ 30 ≤ n) (h : f (z / y) ^ n * f ((z - x) / (y - x)) - 1 ≠ 0) :
    exp (-(n : ℝ) / 100) < ‖f (z / y) ^ n * f ((z - x) / (y - x)) - 1‖ := by
  have pn : 0 < n := by omega
  have pos : 0 < (n : ℝ) := by positivity
  have g (a : K) (he : ‖f a‖ = 1) (hh : Height.logHeight₁ a ≤ 100) :
      max (max ((Module.finrank ℚ K : ℝ) * absLogHeight₁ a) ‖Complex.log (f a)‖) 0.16 ≤ 100 := by
    rw [MatveevTwoLogsComplex.Internal.normalized]
    have e : Complex.log (f a) = ((f a).arg : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [Complex.log_re, Complex.log_im, he]
    rw [e, norm_mul, Complex.norm_real, Complex.norm_I, Real.norm_eq_abs]
    have harg := Complex.abs_arg_le_pi (f a)
    exact max_le (max_le hh (by linarith [Real.pi_lt_d2])) (by norm_num)
  have nz (a : K) (he : ‖f a‖ = 1) : a ≠ 0 := by intro e; simp [e] at he
  obtain ⟨h1, h2⟩ := ratio_height x y z hx hy hz hd
  have mat := matveev_two_logs_complex_lower_bound (B := n) f (nz _ hn1) (nz _ hn2) (n : ℤ) 1
    (by simp) (by norm_num; exact_mod_cast (show 1 ≤ n by omega)) (g _ hn1 h1) (g _ hn2 h2)
    (by rw [zpow_natCast, zpow_one]; exact h)
  rw [zpow_natCast, zpow_one] at mat
  apply lt_of_le_of_lt _ mat
  rw [Real.exp_le_exp]
  let D := (Module.finrank ℚ K : ℝ)
  have d0 : 1 ≤ D := by unfold D; exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  have d1 : D ≤ 9 := by unfold D; exact_mod_cast hd
  have dl : 1 + log D ≤ 9 := by linarith [log_le_sub_one_of_pos (show 0 < D by linarith)]
  have hn' : (10 : ℝ) ^ 30 ≤ n := by exact_mod_cast hn
  have b : 1 + log (2 * (n : ℝ)) ≤ (n : ℝ) / 10 ^ 24 := by
    have e := log_le_sub_one_of_pos (show 0 < 2 * (n : ℝ) / 10 ^ 26 by positivity)
    rw [log_div (by positivity) (by positivity), log_pow] at e
    norm_num at e
    linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10)]
  have t := log_nonneg d0
  have l := log_nonneg (by linarith : (1 : ℝ) ≤ 2 * n)
  rw [neg_div, neg_le_neg_iff]
  calc
    _ ≤ 9.20483 * 10 ^ 11 * (9 : ℝ) ^ 2 * 100 * 100 * 9 * ((n : ℝ) / 10 ^ 24) := by
      unfold D at *
      gcongr
    _ ≤ _ := by linarith

end

section
open IntermediateField Polynomial PerrinNegSq

-- Both adjunctions use the same monic polynomial over the preceding field.
private theorem adjoin_root (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    {x : ℂ} (hx : x ^ 3 = x ^ 2 + x + 1) :
    FiniteDimensional ℚ (adjoinTop K x) ∧
      Module.finrank ℚ (adjoinTop K x) ≤ Module.finrank ℚ K * 3 := by
  let p : K[X] := X ^ 3 - (X ^ 2 + X + 1)
  have hm : p.Monic := by
    apply monic_X_pow_sub
    compute_degree!
  have hd : p.natDegree = 3 := by unfold p; compute_degree!
  have hz : aeval x p = 0 := by simp [p, hx]
  exact ⟨finiteDimensional_adjoinTop K x p hm hz,
    hd ▸ finrank_adjoinTop_le K x p hm hz⟩

private theorem field_separation {a b c : ℂ} (ha : a ^ 3 = a ^ 2 + a + 1)
    (hb : b ^ 3 = b ^ 2 + b + 1) (hc : c ^ 3 = c ^ 2 + c + 1) (hs : a + b + c = 1)
    (hx : ‖c / b‖ = 1) (hz : ‖(c - a) / (b - a)‖ = 1)
    (n : ℕ) (hn : 10 ^ 30 ≤ n) (h : (c / b) ^ n * ((c - a) / (b - a)) - 1 ≠ 0) :
    Real.exp (-(n : ℝ) / 100) < ‖(c / b) ^ n * ((c - a) / (b - a)) - 1‖ := by
  let E := adjoinTop ⊥ a
  let K := adjoinTop E b
  obtain ⟨hf, hE⟩ := adjoin_root ⊥ ha
  have : FiniteDimensional ℚ E := hf
  obtain ⟨hg, hK⟩ := adjoin_root E hb
  have : FiniteDimensional ℚ K := hg
  have : NumberField K := {}
  have hd : Module.finrank ℚ K ≤ 9 := by
    rw [IntermediateField.finrank_bot] at hE
    exact hK.trans (Nat.mul_le_mul_right 3 hE)
  have am : a ∈ K := le_adjoinTop E b (mem_adjoinTop ⊥ a)
  have bm : b ∈ K := mem_adjoinTop E b
  have cm : c ∈ K := by
    rw [show c = 1 - (a + b) by linear_combination hs]
    exact sub_mem (one_mem K) (add_mem am bm)
  let f : K →+* ℂ := K.val.toRingHom
  have root (x : K) (hx : f x ^ 3 = f x ^ 2 + f x + 1) : x ^ 3 = x ^ 2 + x + 1 := by
    apply f.injective
    simpa only [map_pow, map_add, map_one] using hx
  have ht := large_separation f ⟨a, am⟩ ⟨b, bm⟩ ⟨c, cm⟩
    (root _ ha) (root _ hb) (root _ hc) hd
  simp only [map_div₀, map_sub] at ht
  exact ht hx hz n hn h

end

private theorem twelve_lt_exp_three : 12 < exp 3 := by
  rw [show (3 : ℝ) = ↑(3 : ℕ) * (1 : ℝ) by norm_num, exp_nat_mul]
  exact lt_of_lt_of_le (by norm_num : (12 : ℝ) < 2.7 ^ 3)
    (pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) 3)

private theorem separation (R : Roots) (r : ℕ) (hr : 6000 < (r : ℝ) + 1)
    (h : R.gap r ≠ 0) : exp (-((r : ℝ) + 1) / 30) ≤ ‖R.gap r‖ := by
  rcases le_total r (10 ^ 30) with hle | hge
  · apply le_trans _ (medium_separation R.a_one R.root (by linarith [R.hw]) R.square R.hb
      R.norm_bounds.1.le (by rw [norm_sub_rev]; linarith [R.dist.1]) R.unit₁ R.unit₂ r hle)
    have h10 : log 10 < 3 := by
      rw [← exp_lt_exp, exp_log (by norm_num)]
      linarith [twelve_lt_exp_three]
    rw [one_div, ← exp_log (by positivity : (0 : ℝ) < 10 ^ 61), ← exp_neg, exp_le_exp, log_pow]
    push_cast
    linarith
  · apply le_trans _ (field_separation R.real_eq R.complex_eq R.conj_eq R.sum
      R.unit₁ R.unit₂ r hge h).le
    rw [exp_le_exp]
    linarith

private theorem negative_lower (n : ℤ) (hn : n < -6000) (hp : 0 < (tribonacciInt n).natAbs) :
    (n.natAbs : ℝ) / 10 < log (tribonacciInt n).natAbs := by
  obtain ⟨R⟩ := roots_exist
  let r := (-n - 1).toNat
  have nr : -↑r - 1 = n := by unfold r; omega
  have en : (n.natAbs : ℝ) = (r : ℝ) + 1 := by exact_mod_cast (show n.natAbs = r + 1 by omega)
  have hr : 6000 < (r : ℝ) + 1 := by
    rw [← en]
    exact_mod_cast (show 6000 < n.natAbs by omega)
  obtain ⟨hgap, hpair⟩ := R.pair_bound r (by rwa [nr])
  rw [nr] at hpair
  have ht : exp (1 / 2) < R.a := by
    have ht := exp_pos (1 / 2)
    have e : exp (1 / 2) ^ 2 = exp 1 := by
      rw [sq, ← exp_add]
      norm_num
    nlinarith [exp_one_lt_d9, R.ha]
  have hs : exp ((r : ℝ) / 4) ≤ (√R.a) ^ r := by
    rw [show (r : ℝ) / 4 = r * (1 / 2 / 2 : ℝ) by ring, exp_nat_mul, exp_half]
    exact pow_le_pow_left₀ (sqrt_nonneg _) (sqrt_le_sqrt ht.le) r
  have he := (mul_le_mul hs (separation R r hr hgap) (exp_pos _).le
    (by positivity)).trans hpair
  rw [← exp_add] at he
  have he' : 12 * exp (((r : ℝ) + 1) / 10) < 6 * ((tribonacciInt n).natAbs + 1 : ℝ) := by
    apply lt_of_lt_of_le _ he
    apply lt_trans (mul_lt_mul_of_pos_right twelve_lt_exp_three (exp_pos _))
    rw [← exp_add, exp_lt_exp]
    linarith
  rw [en, ← exp_lt_exp, exp_log (by exact_mod_cast hp : 0 < ((tribonacciInt n).natAbs : ℝ))]
  linarith [one_le_exp (by linarith : 0 ≤ ((r : ℝ) + 1) / 10)]

end MetaMathlibExt.TribonacciFactorialProduct

namespace MetaMathlibExt

open TribonacciFactorialProduct

/--
**Tribonacci numbers that are products of factorials.** Let $(T_n)_{n \in \mathbb{Z}}$ be the
integer sequence with $T_0 = 0$, $T_1 = T_2 = 1$ and $T_{j+3} = T_{j+2} + T_{j+1} + T_j$ for
every integer $j$. If $n$ is an integer such that $|T_n| = m_1! \, m_2! \cdots m_k!$ for some
$k \ge 1$ and some positive integers $m_1, \dots, m_k$, then
$n \in \{-9, -8, -7, -5, -3, -2, 1, 2, 3, 4, 7\}$.

Source: Adel Alahmadi and Florian Luca, "On Tribonacci Numbers that are Products of
Factorials", Journal of Integer Sequences 26 (2023), Article 23.2.2, Theorem 2
(label `thm:2`), lines 121-127,
<https://cs.uwaterloo.ca/journals/JIS/VOL26/Luca/luca52.tex>.
-/
public theorem tribonacci_factorialProduct_index_mem
    (T : ℤ → ℤ)
    (hT0 : T 0 = 0)
    (hT1 : T 1 = 1)
    (hT2 : T 2 = 1)
    (hTrec : ∀ j : ℤ, T (j + 3) = T (j + 2) + T (j + 1) + T j)
    (n : ℤ)
    (k : ℕ)
    (hk : 0 < k)
    (m : Fin k → ℕ)
    (hm : ∀ i, 0 < m i)
    (h : (T n).natAbs = ∏ i, (m i).factorial) :
    n ∈ ({-9, -8, -7, -5, -3, -2, 1, 2, 3, 4, 7} : Finset ℤ) := by
  have he := recurrence_ext T tribonacciInt hTrec tribonacciInt_add_three
    (hT0.trans tribonacciInt_zero.symm) (hT1.trans tribonacciInt_one.symm)
    (hT2.trans tribonacciInt_two.symm) n
  rw [he] at h
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have ha : Admissible (tribonacciInt n).natAbs := h.symm ▸ factorial_filter m hm
  rcases le_or_gt n.natAbs 6000 with hn | hn
  · exact finite_range n hn ha walks.1 walks.2
  have hu := log_upper ha hn (valuation_bound n hn)
  rcases lt_or_ge n 0 with hl | hl
  · exact (negative_lower n (by omega) ha.pos).not_ge hu.le |>.elim
  · exact (positive_lower n (by omega)).not_ge hu.le |>.elim

end MetaMathlibExt

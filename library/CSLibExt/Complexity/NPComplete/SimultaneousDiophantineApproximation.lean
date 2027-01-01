/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.SimultaneousDiophantineApproximationDefs
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Karp.ThreeSatEmit
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.FlatMapRange
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Cslib.Foundations.Data.Polynomial.Monotone
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# SAT reduces to GOOD SIMULTANEOUS DIOPHANTINE APPROXIMATION

This module proves that `Cslib.CookLevin.satDec` reduces to the decision problem in
`SimultaneousDiophantineApproximationDefs` by a polynomial-time many-one reduction. The reduction
preserves the decision on every bit string, including malformed SAT encodings. Membership in NP
is a separate statement.

## References

* [F. Eisenbrand and T. Rothvoß, *Recent Hardness Results for Periodic Uni-processor Scheduling*
  (§2, problem (1), p. 3)][eisenbrandRothvoss2010scheduling] (not read; unverified)
-/

namespace MetaMathlibExt.Complexity.NPComplete.SimultaneousDiophantineApproximation

public section

/-! ### Semantics of rational codes, instances and bit strings -/

theorem RatCode.val_eq (q : RatCode) :
    q.val = ((q.1.1 : ℤ) - q.1.2 : ℤ) / (q.2 : ℚ) := by
  simp only [RatCode.val]

theorem wellFormed_iff (i : SimultaneousDiophantineApproximationInstance) :
    WellFormed i ↔ i.1 ≠ [] ∧ (∀ a ∈ i.1, 0 < a.2) ∧ 0 < i.2.2.1 ∧ 0 < i.2.2.2 := Iff.rfl

theorem simultaneousDiophantineApproximationFeasible_iff
    (i : SimultaneousDiophantineApproximationInstance) :
    SimultaneousDiophantineApproximationFeasible i ↔
      ∃ Q : ℕ, 1 ≤ Q ∧ Q ≤ i.2.1 ∧
        ∀ a ∈ i.1, |(round ((Q : ℚ) * a.val) : ℚ) - (Q : ℚ) * a.val| ≤
          (i.2.2.1 : ℚ) / i.2.2.2 := Iff.rfl

open MetaMathlibExt.BitstringEncoding in
theorem simultaneousDiophantineApproximationDec_iff (x : List Bool) :
    simultaneousDiophantineApproximationDec x = true ↔
      ∃ i : SimultaneousDiophantineApproximationInstance, bitDecode x = some i ∧
        WellFormed i ∧ SimultaneousDiophantineApproximationFeasible i := by
  unfold simultaneousDiophantineApproximationDec
  cases bitDecode (α := SimultaneousDiophantineApproximationInstance) x <;> simp

end

open Cslib.Complexity.Karp MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory

/-! ### The coordinates -/

-- The coordinate c / 64^(i+1) - a / 64 combines a block ending at i with the anchor.
-- In particular, the two rows per slot test the digit d and then 2d minus the anchor.
private def row (i c a : ℕ) : RatCode := ((c, a * 64 ^ i), 64 ^ (i + 1))

private def slots (i : ℕ) : List RatCode := [row (i + 1) 1 0, row (i + 1) 2 1]

-- Twice the sum of the three digits, minus twice the anchor.
private def vertex (v : ℕ) : RatCode := row (3 * v + 3) (2 * (64 ^ 2 + 64 + 1)) 2

-- Test the sum of two digits in the same color position at the ends of an edge.
private def clash (u v k : ℕ) : RatCode :=
  ((64 ^ (3 * (max u v - min u v)) + 1, 0), 64 ^ (3 * max u v + k + 1))

private def edge (e : ℕ × ℕ) : List RatCode :=
  [clash e.1 e.2 1, clash e.1 e.2 2, clash e.1 e.2 3]

private def target (n : ℕ) (es : List (ℕ × ℕ)) : SimultaneousDiophantineApproximationInstance :=
  (row 0 1 0 :: ((List.range (3 * n)).flatMap slots ++ (List.range n).map vertex ++
    es.reverse.flatMap edge), 2 * 64 ^ (3 * n), 3, 128)

private theorem target_wf (n : ℕ) (es : List (ℕ × ℕ)) : WellFormed (target n es) := by
  refine ⟨List.cons_ne_nil _ _, ?_, Nat.succ_pos 2, Nat.succ_pos 127⟩
  simp only [target, List.forall_mem_cons, List.forall_mem_append, List.forall_mem_flatMap,
    List.forall_mem_map, slots, vertex, edge, row, clash]
  simp [show ∀ k : ℕ, 0 < 64 ^ k from fun _ => by positivity]

private def Pass (Q : ℕ) (r : RatCode) : Prop :=
  |(round ((Q : ℚ) * r.val) : ℚ) - (Q : ℚ) * r.val| ≤ 3 / 128

private def part (Q i : ℕ) : ℚ := (Q : ℚ) / 64 ^ i

private theorem part_step (Q i : ℕ) : 64 * part Q (i + 1) = part Q i := by
  unfold part
  rw [pow_succ]
  field_simp

private theorem row_val (Q i c a : ℕ) :
    (Q : ℚ) * (row i c a).val = c * part Q (i + 1) - a * part Q 1 := by
  simp only [row, RatCode.val, part]
  push_cast
  rw [pow_succ, pow_one]
  field_simp

private theorem vertex_val (Q v : ℕ) :
    (Q : ℚ) * (vertex v).val =
      2 * (part Q (3 * v + 2) + part Q (3 * v + 3) + part Q (3 * v + 4)) - 2 * part Q 1 := by
  rw [vertex, row_val]
  push_cast
  linarith only [part_step Q (3 * v + 2), part_step Q (3 * v + 3)]

private theorem clash_val (Q u v k : ℕ) :
    (Q : ℚ) * (clash u v k).val = part Q (3 * u + k + 1) + part Q (3 * v + k + 1) := by
  have h (a b : ℕ) (hab : a ≤ b) :
      (Q : ℚ) * ((64 ^ (3 * (b - a)) + 1) / 64 ^ (3 * b + k + 1)) =
        part Q (3 * a + k + 1) + part Q (3 * b + k + 1) := by
    unfold part
    rw [show 3 * b + k + 1 = 3 * (b - a) + (3 * a + k + 1) by omega, pow_add]
    field_simp
  simp only [clash, RatCode.val, Nat.cast_zero, sub_zero]
  push_cast
  rcases le_total u v with huv | hvu
  · rw [max_eq_right huv, min_eq_left huv, h u v huv]
  · rw [max_eq_left hvu, min_eq_right hvu, h v u hvu, add_comm]

/-! ### Reading balanced digits from approximations -/

private def digit (q : ℕ → ℤ) (i : ℕ) : ℤ := q i - 64 * q (i + 1)

-- The q i act as rounded quotients. The error from positions below i is less than 1/32
-- in digit units, so a digit test is unambiguous even after adding several positions.
private def Close (Q : ℕ) (q : ℕ → ℤ) (i : ℕ) : Prop :=
  |part Q i - (q i : ℚ)| ≤ 3 / 128

private theorem digit_error {Q : ℕ} {q : ℕ → ℤ} {i : ℕ} (h : Close Q q i) :
    |64 * (part Q (i + 1) - (q (i + 1) : ℚ)) - digit q i| ≤ 3 / 128 := by
  unfold digit
  push_cast
  rw [mul_sub, part_step, sub_sub_sub_cancel_right]
  exact h

private theorem digit_bound {Q : ℕ} {q : ℕ → ℤ} {i : ℕ}
    (h : Close Q q i) (h' : Close Q q (i + 1)) : |digit q i| ≤ 1 := by
  have h₁ := abs_le.mp (digit_error h)
  have h₂ := abs_le.mp h'
  have hu : |(digit q i : ℚ)| < 2 := abs_lt.mpr (by constructor <;> linarith)
  have : |digit q i| < 2 := by exact_mod_cast hu
  omega

-- Avoid reasoning about carries in each coordinate separately: z is the integral part
-- predicted by the quotients, d the desired linear combination of digits.
private theorem test {x : ℚ} {d z : ℤ} (hd : |d| ≤ 8)
    (herr : |64 * (x - z) - d| ≤ 1 / 4) :
    |(round x : ℚ) - x| ≤ 3 / 128 ↔ |d| ≤ 1 := by
  have hb : |(d : ℚ)| ≤ 8 := by exact_mod_cast hd
  have he := abs_le.mp herr
  have hr : round x = z := by
    have := abs_le.mp hb
    apply round_eq_iff.mpr
    constructor <;> linarith
  rw [hr, abs_le]
  constructor
  · intro h
    have hlt : |(d : ℚ)| < 2 := abs_lt.mpr (by constructor <;> linarith)
    have : |d| < 2 := by exact_mod_cast hlt
    omega
  · intro h
    have h' : |(d : ℚ)| ≤ 1 := by exact_mod_cast h
    have := abs_le.mp h'
    constructor <;> linarith

private theorem slot_test {Q : ℕ} {q : ℕ → ℤ} {i : ℕ}
    (h₀ : Close Q q 0) (hi : Close Q q i) (d₀ : |digit q 0| ≤ 1) (di : |digit q i| ≤ 1) :
    Pass Q (row i 2 1) ↔ |2 * digit q i - digit q 0| ≤ 1 := by
  unfold Pass
  rw [row_val, Nat.cast_one, Nat.cast_ofNat, one_mul]
  apply test (z := 2 * q (i + 1) - q 1) (by rw [abs_le] at d₀ di ⊢; omega)
  push_cast
  have hi' := abs_le.mp (digit_error hi)
  have h₀' := abs_le.mp (digit_error h₀)
  apply abs_le.mpr
  constructor <;> linarith only [hi', h₀']

private theorem vertex_test {Q v : ℕ} {q : ℕ → ℤ}
    (h : ∀ i ≤ 3 * v + 3, Close Q q i) (b : ∀ i ≤ 3 * v + 3, |digit q i| ≤ 1) :
    Pass Q (vertex v) ↔
      digit q (3 * v + 1) + digit q (3 * v + 2) + digit q (3 * v + 3) = digit q 0 := by
  unfold Pass
  rw [vertex_val]
  have h₁ := b (3 * v + 1) (by omega)
  have h₂ := b (3 * v + 2) (by omega)
  have h₃ := b (3 * v + 3) le_rfl
  have h₀ := b 0 (by omega)
  let d := 2 * (digit q (3 * v + 1) + digit q (3 * v + 2) + digit q (3 * v + 3)) - 2 * digit q 0
  refine (test (z := 2 * (q (3 * v + 1 + 1) + q (3 * v + 2 + 1) + q (3 * v + 3 + 1)) - 2 * q 1)
    (d := d) (by unfold d; rw [abs_le] at h₀ h₁ h₂ h₃ ⊢; omega) ?_).trans
      (by unfold d; rw [abs_le]; omega)
  unfold d
  push_cast
  have e (i : ℕ) (hi : i ≤ 3 * v + 3) := abs_le.mp (digit_error (h i hi))
  apply abs_le.mpr
  constructor <;> linarith only [e 0 (by omega), e (3 * v + 1) (by omega), e (3 * v + 2) (by omega),
    e (3 * v + 3) le_rfl]

private theorem edge_test {Q u v k : ℕ} {q : ℕ → ℤ}
    (hu : Close Q q (3 * u + k)) (hv : Close Q q (3 * v + k))
    (bu : |digit q (3 * u + k)| ≤ 1) (bv : |digit q (3 * v + k)| ≤ 1) :
    Pass Q (clash u v k) ↔ |digit q (3 * u + k) + digit q (3 * v + k)| ≤ 1 := by
  unfold Pass
  rw [clash_val]
  apply test (z := q (3 * u + k + 1) + q (3 * v + k + 1)) (by rw [abs_le] at bu bv ⊢; omega)
  push_cast
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp (digit_error hu), abs_le.mp (digit_error hv)]

/-! ### Equivalence to the coloring constraints -/

private theorem pass_rows (Q n : ℕ) (es : List (ℕ × ℕ)) :
    (∀ r ∈ (target n es).1, Pass Q r) ↔
      Pass Q (row 0 1 0) ∧
      (∀ i < 3 * n, Pass Q (row (i + 1) 1 0) ∧ Pass Q (row (i + 1) 2 1)) ∧
      (∀ v < n, Pass Q (vertex v)) ∧
      ∀ e ∈ es, ∀ k : ℕ, 1 ≤ k → k ≤ 3 → Pass Q (clash e.1 e.2 k) := by
  have three (P : ℕ → Prop) : (∀ k, 1 ≤ k → k ≤ 3 → P k) ↔ P 1 ∧ P 2 ∧ P 3 := by
    refine ⟨fun h => ⟨h 1 le_rfl (by decide), h 2 (by decide) (by decide),
      h 3 (by decide) le_rfl⟩, ?_⟩
    rintro ⟨a, b, c⟩ k hk hk'
    rcases (show k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl <;> assumption
  simp only [target, List.forall_mem_cons, List.forall_mem_append, List.forall_mem_flatMap,
    List.forall_mem_map, List.mem_range, List.mem_reverse, slots, edge, and_assoc, three]
  simp

private def Rules (d : ℕ → ℤ) (n : ℕ) (es : List (ℕ × ℕ)) : Prop :=
  (∀ i < 3 * n, |2 * d (i + 1) - d 0| ≤ 1) ∧
  (∀ v < n, d (3 * v + 1) + d (3 * v + 2) + d (3 * v + 3) = d 0) ∧
  ∀ e ∈ es, ∀ k : ℕ, 1 ≤ k → k ≤ 3 → |d (3 * e.1 + k) + d (3 * e.2 + k)| ≤ 1

private theorem bare (Q i : ℕ) : Pass Q (row i 1 0) ↔
    Close Q (fun j => round (part Q j)) (i + 1) := by
  simp only [Pass, row_val, Nat.cast_one, Nat.cast_zero, one_mul, zero_mul, sub_zero, Close]
  rw [abs_sub_comm]

private theorem rules_iff {Q n : ℕ} {q : ℕ → ℤ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n)
    (hc : ∀ i ≤ 3 * n + 1, Close Q q i) :
    (∀ r ∈ (target n es).1, Pass Q r) ↔ Rules (digit q) n es := by
  have hd (i : ℕ) (hi : i ≤ 3 * n) := digit_bound (hc i (by omega)) (hc (i + 1) (by omega))
  have hbare (i : ℕ) (hi : i ≤ 3 * n) : Pass Q (row i 1 0) :=
    (bare Q i).mpr ((round_le _ (q (i + 1))).trans (hc _ (by omega)))
  rw [pass_rows, Rules, and_iff_right (hbare 0 (by omega))]
  refine and_congr (forall_congr' fun i => forall_congr' fun hi => ?_)
    (and_congr (forall_congr' fun v => forall_congr' fun hv => ?_)
      (forall_congr' fun e => forall_congr' fun he => forall_congr' fun k =>
        forall_congr' fun _ => forall_congr' fun hk => ?_))
  · rw [and_iff_right (hbare (i + 1) hi)]
    exact slot_test (hc 0 (by omega)) (hc _ (by omega)) (hd 0 (by omega)) (hd _ hi)
  · exact vertex_test (fun i h => hc i (by omega)) (fun i h => hd i (by omega))
  · obtain ⟨hu, hv⟩ := hb e he
    exact edge_test (hc _ (by omega)) (hc _ (by omega)) (hd _ (by omega)) (hd _ (by omega))

private theorem coloring_of_rules {n : ℕ} {es : List (ℕ × ℕ)} {d : ℕ → ℤ}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (ha : d 0 = 1) (hr : Rules d n es) :
    ∃ c, ColProper c es := by
  obtain ⟨hs, hv, he⟩ := hr
  have pick (v : ℕ) : ∃ k : Fin 3, v < n → d (3 * v + k.val + 1) = 1 := by
    by_cases h : v < n
    · have bit (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 3 * n) : 0 ≤ d i ∧ d i ≤ 1 := by
        have := abs_le.mp (hs (i - 1) (by omega))
        rw [Nat.sub_add_cancel hi] at this
        omega
      have h₁ := bit (3 * v + 1) (by omega) (by omega)
      have h₂ := bit (3 * v + 2) (by omega) (by omega)
      have h₃ := bit (3 * v + 3) (by omega) (by omega)
      have := hv v h
      rcases (show d (3 * v + 1) = 1 ∨ d (3 * v + 2) = 1 ∨ d (3 * v + 3) = 1 by omega) with
        h | h | h
      · exact ⟨0, fun _ => h⟩
      · exact ⟨1, fun _ => h⟩
      · exact ⟨2, fun _ => h⟩
    · exact ⟨0, fun hv => (h hv).elim⟩
  choose c hc using pick
  refine ⟨c, fun e hem hEq => ?_⟩
  have hx := hc e.1 (hb e hem).1
  have hy := hc e.2 (hb e hem).2
  rw [hEq] at hx
  have := abs_le.mp (he e hem ((c e.2).val + 1) (by omega) (by omega))
  rw [← add_assoc, ← add_assoc] at this
  omega

private theorem sound {n : ℕ} {es : List (ℕ × ℕ)} (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n)
    (hf : SimultaneousDiophantineApproximationFeasible (target n es)) :
    ∃ c, ColProper c es := by
  obtain ⟨Q, hQ, hN, hp⟩ := hf
  change Q ≤ 2 * 64 ^ (3 * n) at hN
  change ∀ r ∈ (target n es).1, Pass Q r at hp
  let q (i : ℕ) := round (part Q i)
  have h0 : q 0 = Q := by simp [q, part]
  have hend : q (3 * n + 1) = 0 := by
    apply round_eq_zero_iff.mpr
    have hu : (Q : ℚ) ≤ 2 * 64 ^ (3 * n) := by exact_mod_cast hN
    unfold part
    rw [pow_succ]
    constructor
    · exact le_trans (by norm_num : -(1 / 2 : ℚ) ≤ 0) (by positivity)
    · rw [div_lt_iff₀ (by positivity)]
      linarith only [hu, show (0 : ℚ) < 64 ^ (3 * n) by positivity]
  have hc (i : ℕ) (hi : i ≤ 3 * n + 1) : Close Q q i := by
    obtain ⟨ha, hs, -⟩ := (pass_rows Q n es).mp hp
    match i with
    | 0 => norm_num [Close, h0, part]
    | 1 => exact (bare _ _).mp ha
    | i + 2 => exact (bare _ _).mp (hs i (by omega)).1
  have hr := (rules_iff hb hc).mp hp
  apply coloring_of_rules hb _ hr
  have hd := abs_le.mp (digit_bound (hc 0 (by omega)) (hc 1 (by omega)))
  by_contra hx
  -- A nonpositive anchor makes every digit nonpositive. A positive quotient would then
  -- stay positive all the way up to the final, zero quotient.
  have pos (i : ℕ) (hi : i ≤ 3 * n + 1) : 0 < q i := by
    induction i with
    | zero => omega
    | succ i ih =>
      have h := ih (by omega)
      have h' : digit q i ≤ 0 := by
        cases i with
        | zero => omega
        | succ i => have := abs_le.mp (hr.1 i (by omega)); omega
      unfold digit at h'
      omega
  exact (pos _ le_rfl).ne' hend

/-! ### Writing a coloring into the denominator -/

-- Assemble the word from the most significant end. The strict bound leaves space for the
-- low digit when prepending it, and ensures the quotient just beyond the word is zero.
private theorem write_digits (m : ℕ) (d : ℕ → ℤ) (h : ∀ i, 0 ≤ d i ∧ d i ≤ 1) :
    ∃ q : ℕ → ℤ, 0 ≤ q 0 ∧ q 0 < 2 * 64 ^ m ∧ ∀ i ≤ m, digit q i = d i := by
  induction m generalizing d with
  | zero =>
    refine ⟨fun i => if i = 0 then d 0 else 0, (h 0).1, ?_, ?_⟩
    · simpa using (show d 0 < 2 by have := h 0; omega)
    · intro i hi
      simp [digit, show i = 0 by omega]
  | succ m ih =>
    obtain ⟨q, hl, hu, hd⟩ := ih (fun i => d (i + 1)) (fun i => h (i + 1))
    let r : ℕ → ℤ
      | 0 => d 0 + 64 * q 0
      | i + 1 => q i
    have := h 0
    refine ⟨r, ?_, ?_, ?_⟩
    · change 0 ≤ d 0 + 64 * q 0
      omega
    · rw [pow_succ]
      change d 0 + 64 * q 0 < _
      omega
    · rintro (_ | i) hi
      · simp [digit, r]
      · exact hd i (by omega)

private def indicator (c : ℕ → Fin 3) : ℕ → ℤ
  | 0 => 1
  | i + 1 => if (c (i / 3)).val = i % 3 then 1 else 0

private theorem indicator_rules {es : List (ℕ × ℕ)} {c : ℕ → Fin 3} (h : ColProper c es)
    (n : ℕ) : Rules (indicator c) n es := by
  have val (v k : ℕ) (hk : k < 3) :
      indicator c (3 * v + (k + 1)) = if (c v).val = k then 1 else 0 := by
    rw [← add_assoc, indicator, show (3 * v + k) / 3 = v by omega,
      show (3 * v + k) % 3 = k by omega]
  refine ⟨fun i _ => ?_, fun v _ => ?_, ?_⟩
  · rw [indicator, indicator, abs_le]
    split <;> omega
  · rw [val v 0 (by decide), val v 1 (by decide), val v 2 (by decide), indicator]
    split_ifs <;> omega
  · intro e he k hk hk'
    cases k with
    | zero => omega
    | succ k =>
      rw [val e.1 k (by omega), val e.2 k (by omega), abs_le]
      have := h e he
      split_ifs <;> omega

private theorem complete {n : ℕ} {es : List (ℕ × ℕ)} (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n)
    {c : ℕ → Fin 3} (h : ColProper c es) :
    SimultaneousDiophantineApproximationFeasible (target n es) := by
  have b (i : ℕ) : 0 ≤ indicator c i ∧ indicator c i ≤ 1 := by
    cases i with
    | zero => simp [indicator]
    | succ i => rw [indicator]; split <;> omega
  obtain ⟨q, hl, hu, hd⟩ := write_digits (3 * n) (indicator c) b
  let Q := (q 0).toNat
  have hQ : (Q : ℤ) = q 0 := Int.toNat_of_nonneg hl
  have hpos : 1 ≤ Q := by
    have := hd 0 (by omega)
    rw [digit, indicator] at this
    omega
  have hN : Q ≤ 2 * 64 ^ (3 * n) := by
    have : (Q : ℤ) ≤ 2 * 64 ^ (3 * n) := hQ ▸ hu.le
    exact_mod_cast this
  have hc (i : ℕ) (hi : i ≤ 3 * n + 1) : Close Q q i := by
    induction i with
    | zero => norm_num [Close, part, ← hQ]
    | succ i ih =>
      have e := abs_le.mp (digit_error (ih (by omega)))
      rw [hd i (by omega)] at e
      have lo : (0 : ℚ) ≤ indicator c i := by exact_mod_cast (b i).1
      have up : (indicator c i : ℚ) ≤ 1 := by exact_mod_cast (b i).2
      apply abs_le.mpr
      constructor <;> linarith only [lo, up, e]
  refine ⟨Q, hpos, hN, (rules_iff hb hc).mpr ?_⟩
  obtain ⟨hs, hv, he⟩ := indicator_rules h n
  refine ⟨fun i hi => ?_, fun v hv' => ?_, ?_⟩
  · rw [hd _ hi, hd 0 (by omega)]
    exact hs i hi
  · rw [hd _ (by omega), hd _ (by omega), hd _ (by omega), hd 0 (by omega)]
    exact hv v hv'
  · intro e hem k hk hk'
    obtain ⟨hu, hv⟩ := hb e hem
    rw [hd _ (by omega), hd _ (by omega)]
    exact he e hem k hk hk'

private theorem target_correct {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    col3Dec (encodeE n es) = simultaneousDiophantineApproximationDec (bitEncode (target n es)) := by
  have hr : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  apply Bool.eq_iff_iff.mpr
  rw [col3Dec_encodeE_eq_true, and_iff_right hr, colorable_iff_exists_colProper hb]
  simp only [simultaneousDiophantineApproximationDec, bitDecode_bitEncode, decide_eq_true_eq,
    and_iff_right (target_wf n es)]
  exact ⟨fun ⟨_, hc⟩ => complete hr hc, sound hr⟩

open Cslib.Complexity.PolynomialEncoding.StreamScan Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
open Cslib.Complexity.DenseSAT.Converter (bitEncode_cons bitEncode_eq_flatMap)

/-! ### Collecting polynomial-time outputs along a shrinking input -/

-- Drop one bit from each word until the first word is exhausted. This gives both unary
-- subtraction and a way of paying for output growth from a precomputed padding word.
private theorem polyDrop {f g : Bits → Bits} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun s => (g s).drop (f s).length) := by
  let step (s : Bits) := if (firstFrame s).isEmpty then s else
    delimit (firstFrame s).tail ++ (afterFrame s).tail
  have hid : IsPolyTime (fun s : Bits => s) := polyDecode polyEncode
  have hs : IsPolyTime step := polyIte (polyFirstFrame.comp polyIsEmpty) hid
    (polyPack (polyFirstFrame.comp polyTail) (polyAfterFrame.comp polyTail))
  have hit := hs.iterate 3 (by
    intro s
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_frames s
    unfold step
    split
    · omega
    · rw [List.length_append, length_delimit, List.length_tail, List.length_tail]
      omega)
  have run (x y : Bits) (t : ℕ) (ht : x.length ≤ t) :
      afterFrame (step^[t] (delimit x ++ y)) = y.drop x.length := by
    induction x generalizing t y with
    | nil =>
      have h : step (delimit [] ++ y) = delimit [] ++ y := by simp [step]
      rw [Function.iterate_fixed h]
      simp
    | cons b x ih =>
      cases t with
      | zero => simp at ht
      | succ t =>
        rw [Function.iterate_succ_apply]
        have h : step (delimit (b :: x) ++ y) = delimit x ++ y.tail := by simp [step]
        rw [h, ih _ _ (by simpa using ht)]
        simp [← List.drop_one, List.drop_drop, Nat.add_comm]
  convert ((polyPack hf hg).comp hit).comp polyAfterFrame using 2 with s
  symm
  apply run
  rw [length_bitEncode_bits, List.length_append, length_delimit]
  omega

-- One step consumes a nonempty part of the input, prepending a chunk to an accumulator.
-- No behavior is required on strings outside the given input format.
private inductive Emits (next chunk : Bits → Bits) : Bits → Bits → Prop
  | nil : Emits next chunk [] []
  | cons {x y : Bits} (lt : (next x).length < x.length) (tail : Emits next chunk (next x) y) :
      Emits next chunk x (y ++ chunk x)

private def state (x a pad : Bits) := delimit x ++ (delimit a ++ pad)

private def advance (next chunk : Bits → Bits) (s : Bits) : Bits :=
  let x := firstFrame s
  let a := firstFrame (afterFrame s)
  let pad := afterFrame (afterFrame s)
  if x.isEmpty then s else
    state (next x) (chunk x ++ a) (pad.drop (chunk x ++ chunk x).length)

-- Guard the step on arbitrary (including malformed) states. On an intended state the pad
-- pays two bits per output bit because the accumulator is framed.
private def tick (next chunk : Bits → Bits) (s : Bits) : Bits :=
  let u := advance next chunk s
  if u.length ≤ s.length then u else s

private theorem polyTick {next chunk : Bits → Bits} (hn : IsPolyTime next)
    (hc : IsPolyTime chunk) : IsPolyTime (tick next chunk) := by
  have hid : IsPolyTime (fun s : Bits => s) := polyDecode polyEncode
  have ho := polyFirstFrame.comp hc
  have hu : IsPolyTime (advance next chunk) :=
    polyIte (polyFirstFrame.comp polyIsEmpty) hid
      (polyPack (polyFirstFrame.comp hn)
        (polyPack (polyAppend ho (polyAfterFrame.comp polyFirstFrame))
          (polyDrop (polyAppend ho ho) (polyAfterFrame.comp polyAfterFrame))))
  have h := polyIte ((polyPair hid hu).comp polyLengthLe) hu hid
  unfold tick
  simpa only [Function.comp_def, decide_eq_true_eq] using h

private theorem tick_state {next chunk : Bits → Bits} {x a pad : Bits}
    (hlt : (next x).length < x.length) (hpad : 2 * (chunk x).length ≤ pad.length) :
    tick next chunk (state x a pad) =
      state (next x) (chunk x ++ a) (pad.drop (2 * (chunk x).length)) := by
  have hx : x ≠ [] := by intro h; rw [h] at hlt; simp at hlt
  have h : advance next chunk (state x a pad) =
      state (next x) (chunk x ++ a) (pad.drop (2 * (chunk x).length)) := by
    simp [advance, state, hx, two_mul]
  unfold tick
  dsimp only
  rw [h, ite_eq_left]
  simp only [state, List.length_append, length_delimit, List.length_drop]
  omega

private theorem run_collect {next chunk : Bits → Bits} {p : Polynomial ℕ}
    (hp : ∀ x, (chunk x).length ≤ p.eval x.length) {x y : Bits} (hr : Emits next chunk x y)
    (a pad : Bits) (t : ℕ) (ht : x.length ≤ t)
    (hpad : x.length * (2 * p.eval x.length) ≤ pad.length) :
    firstFrame (afterFrame ((tick next chunk)^[t] (state x a pad))) = y ++ a := by
  induction hr generalizing a pad t with
  | nil =>
    have h : tick next chunk (state [] a pad) = state [] a pad := by
      simp [tick, advance, state]
    rw [Function.iterate_fixed h]
    simp [state]
  | @cons x y hlt _ ih =>
    have hcost : 2 * (chunk x).length + (next x).length * (2 * p.eval (next x).length) ≤
        pad.length := by
      calc
        _ ≤ 2 * p.eval x.length + (next x).length * (2 * p.eval x.length) := by
          gcongr
          exact hp x
        _ = ((next x).length + 1) * (2 * p.eval x.length) := by
          rw [Nat.succ_mul (next x).length, add_comm]
        _ ≤ x.length * (2 * p.eval x.length) := Nat.mul_le_mul_right _ hlt
        _ ≤ _ := hpad
    cases t with
    | zero => omega
    | succ t =>
      rw [Function.iterate_succ_apply, tick_state hlt (show 2 * (chunk x).length ≤ pad.length by
        omega), ih _ _ _ (by omega) (by rw [List.length_drop]; omega), List.append_assoc]

private theorem polyCollect {next chunk : Bits → Bits} (hn : IsPolyTime next)
    (hc : IsPolyTime chunk) :
    ∃ f : Bits → Bits, IsPolyTime f ∧ ∀ x y, Emits next chunk x y → f x = y := by
  obtain ⟨p, hp⟩ := hc.length_bound
  let pad (x : Bits) := List.replicate (x.length * (2 * p.eval x.length)) false
  have hpad : IsPolyTime pad := by
    convert polySize (Polynomial.X * (Polynomial.C 2 * p)) using 2 with x
    unfold pad
    rw [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C]
  have hid : IsPolyTime (fun s : Bits => s) := polyDecode polyEncode
  have hinit : IsPolyTime (fun x => state x [] (pad x)) :=
    polyPack hid (polyPack (polyConst []) hpad)
  have hit := (polyTick hn hc).iterate 0 (by
    intro s
    rw [length_bitEncode_bits, length_bitEncode_bits]
    unfold tick
    dsimp only
    split <;> omega)
  refine ⟨_, ((hinit.comp hit).comp polyAfterFrame).comp polyFirstFrame, fun x y hr => ?_⟩
  simp only [Function.comp_apply]
  rw [run_collect hp hr [] (pad x) _ (by simp [length_bitEncode_bits, state]; omega)
    (by simp [pad]), List.append_nil]

private theorem polyRange (f : ℕ → Bits) (hf : IsPolyTime (fun x : Bits => f x.length)) :
    IsPolyTime (fun x : Bits => (List.range x.length).flatMap f) := by
  refine polyFlatMapRange (n := List.length) (f := fun _ => f) ?_ (polyFirstFrame.comp hf)
  simpa only [Polynomial.eval_X] using polySize Polynomial.X

/-! ### Binary coordinates from unary indices -/

open Computability

private theorem polyZeros (a b : ℕ) :
    IsPolyTime (fun x : Bits => List.replicate (a * x.length + b) false) := by
  convert polySize (Polynomial.C a * Polynomial.X + Polynomial.C b) using 2 with x
  rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_C]

private theorem polyScale (a b c : ℕ) :
    IsPolyTime (fun x : Bits => encodeNat (c * 64 ^ (a * x.length + b))) := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simpa only [zero_mul] using (polyConst (encodeNat 0))
  have sh (m : ℕ) : encodeNat (c * 2 ^ m) = List.replicate m false ++ encodeNat c := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ← mul_assoc, mul_comm _ 2, Emit3.encodeNat_bit0 _ (by positivity), ih,
        List.replicate_succ]
      rfl
  convert polyAppend (polyZeros (6 * a) (6 * b)) (polyConst (encodeNat c)) using 2 with x
  rw [show (64 : ℕ) = 2 ^ 6 from rfl, ← pow_mul, sh, Nat.mul_add, ← Nat.mul_assoc]

private theorem polyRow (a b c d : ℕ) :
    IsPolyTime (fun x : Bits => bitEncode (row (a * x.length + b) c d)) := by
  change IsPolyTime (fun x : Bits =>
    delimit (delimit (encodeNat c) ++ encodeNat (d * 64 ^ (a * x.length + b))) ++
      encodeNat (64 ^ (a * x.length + b + 1)))
  have h := polyPack (polyPack (polyConst (encodeNat c)) (polyScale a b d))
    (polyScale a (b + 1) 1)
  simpa only [one_mul, Nat.add_assoc] using h

private theorem polySlots : IsPolyTime (fun x : Bits => bitEncode (slots x.length)) := by
  have h := polyPack (polyRow 1 1 1 0) (polyPack (polyRow 1 1 2 1) (polyConst []))
  simpa only [one_mul, slots, bitEncode_cons, show bitEncode ([] : List RatCode) = [] from rfl]
    using h

private theorem polyVertex : IsPolyTime (fun x : Bits => delimit (bitEncode (vertex x.length))) :=
  (polyRow 3 3 (2 * (64 ^ 2 + 64 + 1)) 2).comp polyDelimit

-- At positive distance the two one-bits are separated by `18 * distance - 1` zeros.
private theorem polyTwoBits :
    IsPolyTime (fun x : Bits => encodeNat (64 ^ (3 * x.length) + 1)) := by
  have h := polyIte polyIsEmpty (polyConst (encodeNat 2))
    (polyAppend (polyConst [true]) (polyAppend (polyTail.comp (polyZeros 18 17))
      (polyConst [true])))
  convert h using 2 with x
  cases x with
  | nil => rfl
  | cons b x =>
    have hp : (64 : ℕ) ^ (3 * (x.length + 1)) = 2 * 2 ^ (18 * x.length + 17) := by
      rw [show (64 : ℕ) = 2 ^ 6 from rfl, ← pow_mul, ← pow_succ']
      congr 1
      omega
    rw [List.length_cons, hp, Emit3.encodeNat_bit1, Emit3.encodeNat_two_pow]
    rfl

private theorem polyClash {u v : Bits → Bits} (hu : IsPolyTime u) (hv : IsPolyTime v) (k : ℕ) :
    IsPolyTime (fun x => bitEncode (clash (u x).length (v x).length k)) := by
  have le := (polyPair hu hv).comp polyLengthLe
  have hi := polyIte le hu hv
  have lo := polyIte le hv hu
  have h := polyPack (polyPack ((polyDrop lo hi).comp polyTwoBits) (polyConst (encodeNat 0)))
    (hi.comp (polyScale 3 (k + 1) 1))
  convert h using 2 with x
  change delimit (delimit (encodeNat (64 ^ (3 * (max (u x).length (v x).length -
      min (u x).length (v x).length)) + 1)) ++ encodeNat 0) ++
      encodeNat (64 ^ (3 * max (u x).length (v x).length + k + 1)) = _
  by_cases he : (v x).length ≤ (u x).length
  · simp only [Function.comp_apply, decide_eq_true_eq, he, ite_true, min_eq_right he,
      max_eq_left he, List.length_drop, one_mul, Nat.add_assoc]
  · have he' := le_of_not_ge he
    simp only [Function.comp_apply, decide_eq_true_eq, he, ite_false, min_eq_left he',
      max_eq_right he', List.length_drop, one_mul, Nat.add_assoc]

/-! ### From the unary graph to the encoded instance -/

-- Frame each unary field in one scan. Its payload is a string of zeros of the same length.
private def frames := scan (fun (_ : Unit) b => ((), if b then [true, false] else [false]))
  (fun _ => []) ()

private theorem frames_unary (n : ℕ) (r : Bits) :
    frames (List.replicate n true ++ false :: r) =
      delimit (List.replicate n false) ++ frames r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change true :: false :: frames (List.replicate n true ++ false :: r) =
      true :: false :: (delimit (List.replicate n false) ++ frames r)
    rw [ih]

private def edgeFrames (es : List (ℕ × ℕ)) : Bits :=
  es.flatMap fun e => delimit (List.replicate e.1 false) ++ delimit (List.replicate e.2 false)

private theorem frames_encode (n : ℕ) (es : List (ℕ × ℕ)) :
    frames (encodeE n es) = delimit (List.replicate n false) ++ edgeFrames es := by
  rw [encodeE, frames_unary]
  congr 1
  unfold edgeFrames
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.flatMap_cons, List.append_assoc, List.cons_append, List.nil_append,
      frames_unary, ih]

private def edgeChunk (x : Bits) :=
  bitEncode (edge ((firstFrame x).length, (firstFrame (afterFrame x)).length))

private theorem polyEdges : ∃ g : Bits → Bits, IsPolyTime g ∧
    ∀ es, g (edgeFrames es) = bitEncode (es.reverse.flatMap edge) := by
  have h (k : ℕ) := polyClash polyFirstFrame (polyAfterFrame.comp polyFirstFrame) k
  have hchunk : IsPolyTime edgeChunk :=
    polyPack (h 1) (polyPack (h 2) (polyPack (h 3) (polyConst [])))
  obtain ⟨g, hg, he⟩ := polyCollect (polyAfterFrame.comp polyAfterFrame) hchunk
  refine ⟨g, hg, fun es => he _ _ ?_⟩
  induction es with
  | nil => exact .nil
  | cons e es ih =>
    have hf : edgeFrames (e :: es) = delimit (List.replicate e.1 false) ++
        (delimit (List.replicate e.2 false) ++ edgeFrames es) := by
      simp [edgeFrames]
    have hc : edgeChunk (edgeFrames (e :: es)) = bitEncode (edge e) := by
      simp [edgeChunk, hf]
    rw [List.reverse_cons, List.flatMap_append, List.flatMap_singleton,
      bitEncode_eq_flatMap, List.flatMap_append, ← bitEncode_eq_flatMap,
      ← bitEncode_eq_flatMap, ← hc]
    apply Emits.cons
    · simp only [hf, Function.comp_apply, afterFrame_delimit, List.length_append, length_delimit]
      omega
    · simpa only [hf, Function.comp_apply, afterFrame_delimit] using ih

private theorem polyTarget : ∃ f : Bits → Bits, IsPolyTime f ∧
    ∀ n es, f (encodeE n es) = bitEncode (target n es) := by
  obtain ⟨g, hg, he⟩ := polyEdges
  let body (s : Bits) :=
    delimit (bitEncode (row 0 1 0)) ++
      (((List.range (3 * (firstFrame s).length)).flatMap (fun i => bitEncode (slots i)) ++
        (List.range (firstFrame s).length).flatMap (fun v => delimit (bitEncode (vertex v)))) ++
        g (afterFrame s))
  have hs : IsPolyTime (fun s : Bits =>
      (List.range (3 * (firstFrame s).length)).flatMap (fun i => bitEncode (slots i))) := by
    have h := (polyFirstFrame.comp (polyZeros 3 0)).comp
      (polyRange (fun i => bitEncode (slots i)) polySlots)
    simpa only [Function.comp_def, List.length_replicate, Nat.add_zero] using h
  have hv := polyFirstFrame.comp (polyRange (fun v => delimit (bitEncode (vertex v))) polyVertex)
  have hbody : IsPolyTime body := polyPack (polyConst (bitEncode (row 0 1 0)))
    (polyAppend (polyAppend hs hv) (polyAfterFrame.comp hg))
  have h := (show IsPolyTime frames from polyScan _ _ _).comp
    (polyPack hbody (polyPack (polyFirstFrame.comp (polyScale 3 0 2))
      (polyConst (bitEncode ((3, 128) : ℕ × ℕ)))))
  refine ⟨_, h, fun n es => ?_⟩
  simp only [Function.comp_apply, body, frames_encode, firstFrame_delimit, afterFrame_delimit,
    List.length_replicate, he, Nat.add_zero]
  unfold target
  congr 1
  simp only [bitEncode_eq_flatMap, List.flatMap_cons, List.flatMap_append, List.flatMap_assoc,
    List.flatMap_map]

/-- **SAT reduces to GOOD SIMULTANEOUS DIOPHANTINE APPROXIMATION.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Lagarias (1985); Eisenbrand and Rothvoß (2010), problem
(1). -/
public theorem satDec_polyManyOneRed_simultaneousDiophantineApproximation :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec simultaneousDiophantineApproximationDec := by
  obtain ⟨f, hf, he⟩ := polyTarget
  refine ⟨_, isPolyTime_reduceCol.comp hf, fun x => ?_⟩
  obtain ⟨n, es, hx, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, hx, he, target_correct hb]

end MetaMathlibExt.Complexity.NPComplete.SimultaneousDiophantineApproximation

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Combinatorics.BinaryChvatalSankoff

import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Eval
import Mathlib.Tactic.FinCases
import MathlibExt.Probability.Concentration.BoundedDifferences

/-!
# Dančík's lower bound for the binary Chvátal–Sankoff constant

`MathlibExt.Combinatorics.BinaryChvatalSankoffWanted.dancikLowerBound_wanted` proves the
bound $0.773911 ≤ γ$ stated in
`MathlibExt.Combinatorics.BinaryChvatalSankoffWanted.dancikLowerBound`.

We maximize the longest common subsequence length over two prefixes of combined length $n$.
A potential on two seven-bit buffers bounds this maximum from below in expectation. For each
fixed split, concatenating with a second pair of prefixes of exchanged lengths bounds the
expected score by half the expected LCS length of two words of length $n$. McDiarmid's
inequality bounds the extra gain from choosing the split after seeing the words by $o(n)$.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.BinaryChvatalSankoffWanted

noncomputable section

/-- **Statement of Dančík's lower bound.** The proposition that the binary Chvátal–Sankoff
constant $\gamma$ satisfies $0.773911 \le \gamma$. Here $\gamma$ is the limit inferior, as
$n \to \infty$, of $\mathbb{E}[L_n]/n$, where $L_n$ is the length of a longest common
subsequence of two independent uniformly random binary strings of length $n$. -/
def dancikLowerBound : Prop :=
  (773911 : ℝ) / 1000000 ≤ C31a

private abbrev Buffer := Fin 128

private def front (x : Buffer) : Bool := x.val % 2 == 1

private def advance (x : Buffer) (b : Bool) : Buffer :=
  ⟨x.val / 2 + (if b then 64 else 0), by cases b <;> simp <;> omega⟩

-- Value iteration proposes a potential on all pairs of buffers. For equal leading bits,
-- take the mean after a match. Otherwise choose which leading bit to discard.
private def valueStep (values : Array ℤ) : Array ℤ := Id.run do
  let mut next := Array.emptyWithCapacity (128 * 128)
  let value := fun (x y : ℕ) => values[128 * x + y]!
  for x in [:128] do
    for y in [:128] do
      let a := x / 2
      let b := y / 2
      let v := if x % 2 = y % 2 then
          (value a b + value (a + 64) b + value a (b + 64) + value (a + 64) (b + 64))
            / 4 + 452178
        else
          max (value a y + value (a + 64) y) (value x b + value x (b + 64)) / 2 - 773911
      next := next.push v
  return next

-- Encode the deficit from the all-zero state in 24 bits per cell, one integer per row.
-- Only the table is generated at elaboration time. The kernel checks its inequalities below.
private def certificate : List ℕ := Id.run do
  let mut values := Array.replicate (128 * 128) (0 : ℤ)
  for _ in [:40] do
    values := valueStep values
  let peak := values[0]!
  return (List.range 128).map fun x =>
    (List.range 128).foldr (fun y rest =>
      (peak - values[128 * x + y]!).toNat + (rest <<< 24)) 0

private def packedRows : List ℕ := eval% certificate

private def loss (x y : Buffer) : ℕ :=
  (packedRows[x.val]?.getD 0 >>> (24 * y.val)) % 16777216

-- One unit of potential is one two-millionth of a match. The constant shift
-- ensures that the bound holds even with just one bit left in the budget.
private def potential (x y : Buffer) : ℤ :=
  -(loss x y : ℤ) - 773911

private theorem potential_le (x y : Buffer) : potential x y ≤ -773911 := by
  unfold potential
  omega

private def skipLeft (x y : Buffer) : ℤ :=
  potential (advance x false) y + potential (advance x true) y

private def skipRight (x y : Buffer) : ℤ :=
  potential x (advance y false) + potential x (advance y true)

private def matchBoth (x y : Buffer) : ℤ :=
  skipLeft x (advance y false) + skipLeft x (advance y true)

private def localBound (x y : Buffer) : Prop :=
  if front x = front y then
    4 * (potential x y - 452178) ≤ matchBoth x y
  else
    2 * (potential x y + 773911) ≤ max (skipLeft x y) (skipRight x y)

private def checkState (i j : ℕ) : Bool :=
  if h : i < 128 ∧ j < 128 then
    if front ⟨i, h.1⟩ = front ⟨j, h.2⟩ then
      decide (4 * (potential ⟨i, h.1⟩ ⟨j, h.2⟩ - 452178) ≤ matchBoth ⟨i, h.1⟩ ⟨j, h.2⟩)
    else
      decide (2 * (potential ⟨i, h.1⟩ ⟨j, h.2⟩ + 773911) ≤
        max (skipLeft ⟨i, h.1⟩ ⟨j, h.2⟩) (skipRight ⟨i, h.1⟩ ⟨j, h.2⟩))
  else false

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
-- Each chunk checks 1024 states by kernel reduction.
private theorem scanChunk (i : Fin 16) :
    (List.range 8).all (fun j =>
      (List.range 128).all (checkState (8 * i.val + j))) = true := by
  fin_cases i <;> decide +kernel

private theorem localBound_holds (x y : Buffer) : localBound x y := by
  have hi : x.val / 8 < 16 := by omega
  have h := List.all_eq_true.mp (scanChunk ⟨x.val / 8, hi⟩)
    (x.val % 8) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have h' := List.all_eq_true.mp h y.val (List.mem_range.mpr y.isLt)
  have hx : 8 * (x.val / 8) + x.val % 8 = x.val := by omega
  simp only [hx, checkState, x.isLt, y.isLt, and_self, dite_true] at h'
  by_cases he : front x = front y
  · simpa only [localBound, he, ite_true, decide_eq_true_eq] using h'
  · simpa only [localBound, he, ite_false, decide_eq_true_eq] using h'

open List
open scoped BigOperators

private def bits : ℕ → ℕ → List Bool
  | 0, _ => []
  | k + 1, x => (x % 2 == 1) :: bits k (x / 2)

private theorem bits_append (k x : ℕ) (b : Bool) (hx : x < 2 ^ k) :
    bits k x ++ [b] = bits (k + 1) (x + if b then 2 ^ k else 0) := by
  induction k generalizing x with
  | zero =>
    have : x = 0 := by simpa using hx
    subst x
    cases b <;> rfl
  | succ k ih =>
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
    have hbit : (x + (if b then 2 ^ (k + 1) else 0)) % 2 = x % 2 := by
      rw [hpow]
      cases b <;> simp
    have hshift : (x + (if b then 2 ^ (k + 1) else 0)) / 2 =
        x / 2 + (if b then 2 ^ k else 0) := by
      rw [hpow]
      cases b
      · simp
      · simp
        omega
    simp only [bits, cons_append, hbit, hshift, cons.injEq, true_and]
    exact ih _ (by omega)

private def buffered (x : Buffer) (xs : List Bool) : List Bool := bits 7 x.val ++ xs

private theorem buffered_cons (x : Buffer) (b : Bool) (xs : List Bool) :
    buffered x (b :: xs) = front x :: buffered (advance x b) xs := by
  have h := bits_append 6 (x.val / 2) b (by have := x.isLt; omega)
  change front x :: (bits 6 (x.val / 2) ++ b :: xs) =
    front x :: (bits 7 (advance x b).val ++ xs)
  congr 1
  change bits 6 (x.val / 2) ++ b :: xs =
    bits (6 + 1) (x.val / 2 + if b then 2 ^ 6 else 0) ++ xs
  simpa only [List.append_assoc, List.singleton_append] using congrArg (· ++ xs) h

private def score (xs ys : List Bool) : ℕ :=
  (Cslib.Algorithms.Lean.longestCommonSubsequence xs ys).ret.1

private theorem score_spec (xs ys : List Bool) :
    (∃ z, z <+ xs ∧ z <+ ys ∧ z.length = score xs ys) ∧
      ∀ z, z <+ xs → z <+ ys → z.length ≤ score xs ys := by
  obtain ⟨hlen, hx, hy, hmax⟩ := Cslib.Algorithms.Lean.longestCommonSubsequence_correct xs ys
  exact ⟨⟨_, hx, hy, hlen⟩, fun z hzx hzy => (hmax z hzx hzy).trans_eq hlen⟩

private theorem score_swap (xs ys : List Bool) : score xs ys = score ys xs := by
  apply le_antisymm
  · obtain ⟨z, hx, hy, hz⟩ := (score_spec xs ys).1
    rw [← hz]
    exact (score_spec ys xs).2 z hy hx
  · obtain ⟨z, hy, hx, hz⟩ := (score_spec ys xs).1
    rw [← hz]
    exact (score_spec xs ys).2 z hx hy

private theorem score_append (xs ys us vs : List Bool) :
    score xs ys + score us vs ≤ score (xs ++ us) (ys ++ vs) := by
  obtain ⟨z, hx, hy, hz⟩ := (score_spec xs ys).1
  obtain ⟨w, hu, hv, hw⟩ := (score_spec us vs).1
  simpa only [length_append, hz, hw] using
    (score_spec (xs ++ us) (ys ++ vs)).2 (z ++ w) (hx.append hu) (hy.append hv)

-- The best common subsequence using prefixes of combined length at most n.
private def prefixScore (n : ℕ) (xs ys : List Bool) : ℕ :=
  (Finset.range (n + 1)).sup fun i => score (xs.take i) (ys.take (n - i))

private theorem prefixScore_ge {n i j : ℕ} {xs ys z : List Bool}
    (hij : i + j ≤ n) (hx : z <+ xs.take i) (hy : z <+ ys.take j) :
    z.length ≤ prefixScore n xs ys := by
  have htake : ys.take j <+ ys.take (n - i) := by
    have h : j ≤ n - i := by omega
    simpa [List.take_take, min_eq_left h, min_eq_right h] using
      (List.take_sublist j (ys.take (n - i)))
  exact ((score_spec _ _).2 z hx (hy.trans htake)).trans
    (Finset.le_sup (f := fun k => score (xs.take k) (ys.take (n - k)))
      (Finset.mem_range.mpr (by omega)))

private theorem prefixScore_skip_left (n : ℕ) (a : Bool) (xs ys : List Bool) :
    prefixScore n xs ys ≤ prefixScore (n + 1) (a :: xs) ys := by
  apply Finset.sup_le
  intro i hi
  have hi' := Finset.mem_range.mp hi
  obtain ⟨z, hx, hy, hz⟩ := (score_spec (xs.take i) (ys.take (n - i))).1
  rw [← hz]
  apply prefixScore_ge (i := i + 1) (j := n - i) (by omega)
  · exact hx.cons a
  · exact hy

private theorem prefixScore_skip_right (n : ℕ) (b : Bool) (xs ys : List Bool) :
    prefixScore n xs ys ≤ prefixScore (n + 1) xs (b :: ys) := by
  apply Finset.sup_le
  intro i hi
  have hi' := Finset.mem_range.mp hi
  obtain ⟨z, hx, hy, hz⟩ := (score_spec (xs.take i) (ys.take (n - i))).1
  rw [← hz]
  exact prefixScore_ge (j := n - i + 1) (by omega) hx (hy.cons b)

private theorem prefixScore_match (n : ℕ) (a : Bool) (xs ys : List Bool) :
    prefixScore n xs ys + 1 ≤ prefixScore (n + 2) (a :: xs) (a :: ys) := by
  have h : prefixScore n xs ys ≤ prefixScore (n + 2) (a :: xs) (a :: ys) - 1 := by
    apply Finset.sup_le
    intro i hi
    have hi' := Finset.mem_range.mp hi
    obtain ⟨z, hx, hy, hz⟩ := (score_spec (xs.take i) (ys.take (n - i))).1
    have hs := prefixScore_ge (n := n + 2) (i := i + 1) (j := n - i + 1)
      (xs := a :: xs) (ys := a :: ys) (z := a :: z) (by omega)
      (hx.cons_cons a) (hy.cons_cons a)
    simp only [length_cons, hz] at hs
    omega
  have hpos : 1 ≤ prefixScore (n + 2) (a :: xs) (a :: ys) :=
    prefixScore_ge (i := 1) (j := 1) (z := [a]) (by omega) (by simp) (by simp)
  omega

private noncomputable def meanWords (m n : ℕ) (f : List Bool → List Bool → ℝ) : ℝ :=
  𝔼 x : BinaryString m, 𝔼 y : BinaryString n, f (List.ofFn x) (List.ofFn y)

private theorem meanWords_mono (m n : ℕ) (f g : List Bool → List Bool → ℝ)
    (h : ∀ x y, f x y ≤ g x y) : meanWords m n f ≤ meanWords m n g :=
  Finset.expect_le_expect fun _ _ => Finset.expect_le_expect fun _ _ => h _ _

private theorem meanWords_const (m n : ℕ) (r : ℝ) :
    meanWords m n (fun _ _ => r) = r := by
  simp [meanWords]

private theorem meanWords_add (m n : ℕ) (f g : List Bool → List Bool → ℝ) :
    meanWords m n (fun x y => f x y + g x y) = meanWords m n f + meanWords m n g := by
  simp only [meanWords, Finset.expect_add_distrib]

private theorem meanWords_swap (m n : ℕ) (f : List Bool → List Bool → ℝ) :
    meanWords m n f = meanWords n m (fun y x => f x y) :=
  Finset.expect_comm _ _ _

private theorem meanWords_cons_left (m n : ℕ) (f : List Bool → List Bool → ℝ) :
    meanWords (m + 1) n f =
      (meanWords m n (fun x y => f (false :: x) y) +
       meanWords m n (fun x y => f (true :: x) y)) / 2 := by
  unfold meanWords
  let e := Fin.consEquiv (fun _ : Fin (m + 1) => Bool)
  rw [← Fintype.expect_equiv e
    (fun p => 𝔼 y : BinaryString n, f (List.ofFn (e p)) (List.ofFn y))
    (fun x => 𝔼 y : BinaryString n, f (List.ofFn x) (List.ofFn y)) (fun _ => rfl),
    ← Finset.univ_product_univ, Finset.expect_product]
  dsimp only [e]
  simp only [Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_bool, Fintype.sum_bool, add_comm]
  rfl

private theorem meanWords_cons_right (m n : ℕ) (f : List Bool → List Bool → ℝ) :
    meanWords m (n + 1) f =
      (meanWords m n (fun x y => f x (false :: y)) +
       meanWords m n (fun x y => f x (true :: y))) / 2 := by
  rw [meanWords_swap m (n + 1), meanWords_cons_left, meanWords_swap n m, meanWords_swap n m]

private abbrev rate : ℝ := (773911 : ℝ) / 2000000

private noncomputable def bias (x y : Buffer) : ℝ := (potential x y : ℝ) / 2000000

private theorem bias_step (x y : Buffer) :
    if front x = front y then
      bias x y + 2 * rate ≤ 1 +
        ((bias (advance x false) (advance y false) + bias (advance x true) (advance y false)) +
         (bias (advance x false) (advance y true) + bias (advance x true) (advance y true))) / 4
    else
      (bias x y + rate ≤ (bias (advance x false) y + bias (advance x true) y) / 2) ∨
      (bias x y + rate ≤ (bias x (advance y false) + bias x (advance y true)) / 2) := by
  have h := localBound_holds x y
  by_cases he : front x = front y
  · simp only [he, ite_true, localBound, matchBoth, skipLeft] at h ⊢
    have h' := Int.cast_le (R := ℝ).mpr h
    push_cast at h'
    unfold bias
    linarith
  · simp only [he, ite_false, localBound, le_max_iff, skipLeft, skipRight] at h ⊢
    rcases h with h | h
    · left
      have h' := Int.cast_le (R := ℝ).mpr h
      push_cast at h'
      unfold bias
      linarith
    · right
      have h' := Int.cast_le (R := ℝ).mpr h
      push_cast at h'
      unfold bias
      linarith

private noncomputable def meanBuffered (k m n : ℕ) (x y : Buffer) : ℝ :=
  meanWords m n fun xs ys => (prefixScore k (buffered x xs) (buffered y ys) : ℝ)

private theorem meanBuffered_lower (k m n : ℕ) (hm : k ≤ m) (hn : k ≤ n) (x y : Buffer) :
    rate * k + bias x y ≤ meanBuffered k m n x y := by
  induction k using Nat.strong_induction_on generalizing m n x y with
  | ind k ih =>
    by_cases hk : k < 2
    · have hp : (potential x y : ℝ) ≤ -773911 := by exact_mod_cast potential_le x y
      have hkr : (k : ℝ) ≤ 1 := by exact_mod_cast (show k ≤ 1 by omega)
      have h0 : 0 ≤ meanBuffered k m n x y := by
        rw [← meanWords_const m n 0]
        exact meanWords_mono _ _ _ _ (fun _ _ => Nat.cast_nonneg _)
      unfold bias
      linarith
    · obtain ⟨k, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
      obtain ⟨m, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
      obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
      have hstep := bias_step x y
      by_cases he : front x = front y
      · simp only [he, ite_true] at hstep
        have hmatch (a b : Bool) :
            1 + meanBuffered k m n (advance x a) (advance y b) ≤
              meanWords m n (fun xs ys =>
                (prefixScore (k + 2) (buffered x (a :: xs)) (buffered y (b :: ys)) : ℝ)) := by
          rw [← meanWords_const m n 1, meanBuffered, ← meanWords_add]
          apply meanWords_mono
          intro xs ys
          rw [buffered_cons x, buffered_cons y, he, add_comm]
          exact_mod_cast prefixScore_match k (front y)
            (buffered (advance x a) xs) (buffered (advance y b) ys)
        have hsub (a b : Bool) := ih k (by omega) m n (by omega) (by omega)
          (advance x a) (advance y b)
        simp only [meanBuffered, meanWords_cons_left, meanWords_cons_right, Nat.cast_add,
          Nat.cast_ofNat]
        simp only [rate] at hstep hsub ⊢
        linarith only [hstep, hmatch false false, hmatch true false, hmatch false true,
          hmatch true true,
          hsub false false, hsub true false, hsub false true, hsub true true]
      · simp only [he, ite_false] at hstep
        rcases hstep with hleft | hright
        · have hskip (a : Bool) :
              meanBuffered (k + 1) m (n + 1) (advance x a) y ≤
                meanWords m (n + 1) (fun xs ys =>
                  (prefixScore (k + 2) (buffered x (a :: xs)) (buffered y ys) : ℝ)) := by
            apply meanWords_mono
            intro xs ys
            rw [buffered_cons x]
            exact_mod_cast prefixScore_skip_left (k + 1) (front x)
              (buffered (advance x a) xs) (buffered y ys)
          have hsub (a : Bool) := ih (k + 1) (by omega) m (n + 1) (by omega) (by omega)
            (advance x a) y
          simp only [meanBuffered, meanWords_cons_left, Nat.cast_add, Nat.cast_ofNat]
          simp only [rate, Nat.cast_add, Nat.cast_one] at hsub
          simp only [rate] at hleft ⊢
          linarith only [hleft, hskip false, hskip true, hsub false, hsub true]
        · have hskip (b : Bool) :
              meanBuffered (k + 1) (m + 1) n x (advance y b) ≤
                meanWords (m + 1) n (fun xs ys =>
                  (prefixScore (k + 2) (buffered x xs) (buffered y (b :: ys)) : ℝ)) := by
            apply meanWords_mono
            intro xs ys
            rw [buffered_cons y]
            exact_mod_cast prefixScore_skip_right (k + 1) (front y)
              (buffered x xs) (buffered (advance y b) ys)
          have hsub (b : Bool) := ih (k + 1) (by omega) (m + 1) n (by omega) (by omega)
            x (advance y b)
          simp only [meanBuffered, meanWords_cons_right, Nat.cast_add, Nat.cast_ofNat]
          simp only [rate, Nat.cast_add, Nat.cast_one] at hsub
          simp only [rate] at hright ⊢
          linarith only [hright, hskip false, hskip true, hsub false, hsub true]

-- Intersect two sublists of a common list, counting how many entries can be lost.
private theorem sublist_intersection {zs xs us : List Bool} (hz : zs <+ xs) (hu : us <+ xs) :
    ∃ w, w <+ zs ∧ w <+ us ∧ zs.length + us.length ≤ w.length + xs.length := by
  induction hu generalizing zs with
  | slnil =>
    cases hz
    exact ⟨[], .slnil, .slnil, by simp⟩
  | cons a hu ih =>
    cases hz with
    | cons _ hz =>
      obtain ⟨w, h₁, h₂, hw⟩ := ih hz
      exact ⟨w, h₁, h₂, by simp only [length_cons]; omega⟩
    | cons_cons _ hz =>
      obtain ⟨w, h₁, h₂, hw⟩ := ih hz
      exact ⟨w, h₁.cons a, h₂, by simp only [length_cons]; omega⟩
  | cons_cons a hu ih =>
    cases hz with
    | cons _ hz =>
      obtain ⟨w, h₁, h₂, hw⟩ := ih hz
      exact ⟨w, h₁, h₂.cons a, by simp only [length_cons]; omega⟩
    | cons_cons _ hz =>
      obtain ⟨w, h₁, h₂, hw⟩ := ih hz
      exact ⟨a :: w, h₁.cons_cons a, h₂.cons_cons a, by simp only [length_cons]; omega⟩

private theorem score_sublist_left {xs us ys : List Bool} (h : us <+ xs) :
    score us ys ≤ score xs ys := by
  obtain ⟨z, hx, hy, hz⟩ := (score_spec us ys).1
  rw [← hz]
  exact (score_spec xs ys).2 z (hx.trans h) hy

private theorem score_loss_left {xs ys us : List Bool} (h : us <+ xs) :
    score xs ys + us.length ≤ score us ys + xs.length := by
  obtain ⟨z, hx, hy, hz⟩ := (score_spec xs ys).1
  obtain ⟨w, hwz, hwu, hw⟩ := sublist_intersection hx h
  have := (score_spec us ys).2 w hwu (hwz.trans hy)
  omega

private theorem prefixScore_swap (n : ℕ) (xs ys : List Bool) :
    prefixScore n xs ys = prefixScore n ys xs := by
  have h (u v : List Bool) : prefixScore n u v ≤ prefixScore n v u := by
    apply Finset.sup_le
    intro i hi
    have hi' := Finset.mem_range.mp hi
    obtain ⟨z, hu, hv, hz⟩ := (score_spec (u.take i) (v.take (n - i))).1
    rw [← hz]
    exact prefixScore_ge (by omega) hv hu
  exact le_antisymm (h xs ys) (h ys xs)

private theorem prefixScore_cons_le (n : ℕ) (a : Bool) (xs ys : List Bool) :
    prefixScore n (a :: xs) ys ≤ prefixScore n xs ys + 1 := by
  apply Finset.sup_le
  intro i hi
  have hi' := Finset.mem_range.mp hi
  cases i with
  | zero =>
    have h := Finset.le_sup (f := fun j => score (xs.take j) (ys.take (n - j)))
      (s := Finset.range (n + 1)) (Finset.mem_range.mpr (by omega : 0 < n + 1))
    exact h.trans (Nat.le_succ _)
  | succ i =>
    have h₁ := score_loss_left (ys := ys.take (n - (i + 1)))
      ((List.Sublist.refl (xs.take i)).cons a)
    obtain ⟨z, hx, hy, hz⟩ := (score_spec (xs.take i) (ys.take (n - (i + 1)))).1
    have h₂ := prefixScore_ge (n := n) (by omega) hx hy
    simp only [List.take_succ_cons, List.length_cons] at h₁ ⊢
    omega

private theorem prefixScore_append_le (n : ℕ) (u xs ys : List Bool) :
    prefixScore n (u ++ xs) ys ≤ prefixScore n xs ys + u.length := by
  induction u with
  | nil => simp
  | cons a u ih =>
    simp only [cons_append, length_cons]
    have := prefixScore_cons_le n a (u ++ xs) ys
    omega

private noncomputable def meanPrefix (n : ℕ) : ℝ :=
  meanWords n n fun xs ys => (prefixScore n xs ys : ℝ)

private theorem meanPrefix_lower (n : ℕ) : rate * n - 15 ≤ meanPrefix n := by
  have hb := meanBuffered_lower n n n le_rfl le_rfl 0 0
  have hbias : -1 ≤ bias 0 0 := by
    have h : loss 0 0 = 0 := by decide +kernel
    norm_num [bias, potential, h]
  have hm : meanBuffered n n n 0 0 ≤ meanPrefix n + 14 := by
    rw [meanPrefix, ← meanWords_const n n 14, ← meanWords_add, meanBuffered]
    apply meanWords_mono
    intro xs ys
    have h₁ := prefixScore_append_le n (bits 7 0) xs (buffered 0 ys)
    have h₂ := prefixScore_append_le n (bits 7 0) ys xs
    rw [prefixScore_swap n (bits 7 0 ++ ys) xs, prefixScore_swap n ys xs] at h₂
    change prefixScore n (buffered 0 xs) (buffered 0 ys) ≤
      prefixScore n xs (buffered 0 ys) + 7 at h₁
    change prefixScore n xs (buffered 0 ys) ≤ prefixScore n xs ys + 7 at h₂
    exact_mod_cast (show prefixScore n (buffered 0 xs) (buffered 0 ys) ≤
      prefixScore n xs ys + 14 by omega)
  linarith

private theorem meanWords_eq_expectedLCSLength (n : ℕ) :
    meanWords n n (fun xs ys => (score xs ys : ℝ)) = expectedLCSLength n := by
  rw [expectedLCSLength, uniformBinaryStringPairs, ← Fintype.expect_eq_sum_div_card,
    ← Finset.univ_product_univ, Finset.expect_product]
  rfl

private theorem expect_append (m n : ℕ) (g : List Bool → ℝ) :
    (𝔼 x : BinaryString (m + n), g (List.ofFn x)) =
      𝔼 x : BinaryString m, 𝔼 y : BinaryString n, g (List.ofFn x ++ List.ofFn y) := by
  let e := Fin.appendEquiv m n (α := Bool)
  rw [← Fintype.expect_equiv e (fun p => g (List.ofFn (e p)))
      (fun x => g (List.ofFn x)) (fun _ => rfl),
    ← Finset.univ_product_univ, Finset.expect_product]
  exact Finset.expect_congr rfl fun x _ =>
    Finset.expect_congr rfl fun y _ => by
      change g (List.ofFn (Fin.append x y)) = _
      rw [List.ofFn_fin_append]

private theorem expect_append_of_eq {m n k : ℕ} (h : m + n = k) (g : List Bool → ℝ) :
    (𝔼 x : BinaryString k, g (List.ofFn x)) =
      𝔼 x : BinaryString m, 𝔼 y : BinaryString n, g (List.ofFn x ++ List.ofFn y) := by
  subst k
  exact expect_append m n g

private theorem expect_take {m n : ℕ} (h : m ≤ n) (g : List Bool → ℝ) :
    (𝔼 x : BinaryString n, g ((List.ofFn x).take m)) =
      𝔼 x : BinaryString m, g (List.ofFn x) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  apply (expect_append m k (fun xs => g (xs.take m))).trans
  simp

private theorem mean_cut_le (n i : ℕ) (hi : i ≤ n) :
    2 * meanWords n n (fun xs ys => (score (xs.take i) (ys.take (n - i)) : ℝ)) ≤
      expectedLCSLength n := by
  let j := n - i
  have hij : i + j = n := by omega
  have hji : j + i = n := by omega
  have hcut :
      meanWords n n (fun xs ys => (score (xs.take i) (ys.take j) : ℝ)) =
        meanWords i j (fun xs ys => (score xs ys : ℝ)) := by
    unfold meanWords
    calc
      _ = 𝔼 x : BinaryString i, 𝔼 y : BinaryString n,
            (score (List.ofFn x) ((List.ofFn y).take j) : ℝ) :=
        expect_take hi (fun xs => 𝔼 y : BinaryString n,
          (score xs ((List.ofFn y).take j) : ℝ))
      _ = _ := Finset.expect_congr rfl fun x _ =>
        expect_take (Nat.sub_le n i) (fun ys => (score (List.ofFn x) ys : ℝ))
  change 2 * meanWords n n (fun xs ys => (score (xs.take i) (ys.take j) : ℝ)) ≤ _
  rw [hcut, ← meanWords_eq_expectedLCSLength]
  have hswap : meanWords j i (fun xs ys => (score xs ys : ℝ)) =
      meanWords i j (fun xs ys => (score xs ys : ℝ)) := by
    rw [meanWords_swap j i]
    simp only [score_swap]
  let f := fun a b : List Bool => (score a b : ℝ)
  have hmain :
      meanWords i j f + meanWords j i f ≤ meanWords n n f := by
    have hsum : meanWords n n f =
        𝔼 a : BinaryString i, 𝔼 b : BinaryString j,
          𝔼 c : BinaryString j, 𝔼 d : BinaryString i,
            f (List.ofFn a ++ List.ofFn c) (List.ofFn b ++ List.ofFn d) := by
      calc
        meanWords n n f =
            𝔼 a : BinaryString i, 𝔼 c : BinaryString j, 𝔼 y : BinaryString n,
              f (List.ofFn a ++ List.ofFn c) (List.ofFn y) := by
          exact expect_append_of_eq hij
            (fun xs => 𝔼 y : BinaryString n, f xs (List.ofFn y))
        _ = 𝔼 a : BinaryString i, 𝔼 c : BinaryString j,
              𝔼 b : BinaryString j, 𝔼 d : BinaryString i,
                f (List.ofFn a ++ List.ofFn c) (List.ofFn b ++ List.ofFn d) := by
          apply Finset.expect_congr rfl
          intro a _
          apply Finset.expect_congr rfl
          intro c _
          exact expect_append_of_eq hji (f (List.ofFn a ++ List.ofFn c))
        _ = _ := Finset.expect_congr rfl fun _ _ => Finset.expect_comm _ _ _
    rw [hsum]
    have hle : (𝔼 a : BinaryString i, 𝔼 b : BinaryString j,
          𝔼 c : BinaryString j, 𝔼 d : BinaryString i,
            (f (List.ofFn a) (List.ofFn b) + f (List.ofFn c) (List.ofFn d))) ≤
        𝔼 a : BinaryString i, 𝔼 b : BinaryString j,
          𝔼 c : BinaryString j, 𝔼 d : BinaryString i,
            f (List.ofFn a ++ List.ofFn c) (List.ofFn b ++ List.ofFn d) := by
      apply Finset.expect_le_expect
      intro a _
      apply Finset.expect_le_expect
      intro b _
      apply Finset.expect_le_expect
      intro c _
      apply Finset.expect_le_expect
      intro d _
      dsimp only [f]
      exact_mod_cast score_append (List.ofFn a) (List.ofFn b) (List.ofFn c) (List.ofFn d)
    simpa only [Finset.expect_add_distrib, Fintype.expect_const, meanWords] using hle
  dsimp only [f] at hmain
  rw [hswap] at hmain
  linarith

private theorem common_without (i : ℕ) {xs ys : List Bool}
    (hl : xs.length = ys.length) (h : ∀ j, j ≠ i → xs[j]? = ys[j]?) :
    ∃ w, w <+ xs ∧ w <+ ys ∧ xs.length ≤ w.length + 1 := by
  induction xs generalizing ys i with
  | nil =>
    have : ys = [] := by simpa using hl.symm
    subst ys
    exact ⟨[], .slnil, .slnil, by simp⟩
  | cons a xs ih =>
    cases ys with
    | nil => simp at hl
    | cons b ys =>
      cases i with
      | zero =>
        have htail : xs = ys := by
          apply List.ext_getElem?
          intro j
          simpa using h (j + 1) (by omega)
        subst ys
        exact ⟨xs, (List.Sublist.refl xs).cons a, (List.Sublist.refl xs).cons b, le_rfl⟩
      | succ i =>
        have he : a = b := by simpa using h 0 (by omega)
        subst b
        obtain ⟨w, hx, hy, hw⟩ := ih i (by simpa using hl) (fun j hj => by
          simpa using h (j + 1) (by omega))
        refine ⟨a :: w, hx.cons_cons a, hy.cons_cons a, ?_⟩
        simp only [length_cons]
        omega

private theorem score_diff_left {xs us ys : List Bool} (i : ℕ)
    (hl : xs.length = us.length) (h : ∀ j, j ≠ i → xs[j]? = us[j]?) :
    |(score xs ys : ℝ) - score us ys| ≤ 1 := by
  obtain ⟨w, h₁, h₂, hw⟩ := common_without i hl h
  have hu := score_loss_left (ys := ys) h₁
  have hv := score_loss_left (ys := ys) h₂
  have h₃ := score_sublist_left (ys := ys) h₁
  have h₄ := score_sublist_left (ys := ys) h₂
  have h' : (score us ys : ℝ) ≤ score xs ys + 1 := by
    exact_mod_cast (show score us ys ≤ score xs ys + 1 by omega)
  have h'' : (score xs ys : ℝ) ≤ score us ys + 1 := by
    exact_mod_cast (show score xs ys ≤ score us ys + 1 by omega)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private abbrev PairTape (n : ℕ) := Fin n → Bool × Bool

private def tapeEquiv (n : ℕ) : PairTape n ≃ BinaryStringPair n where
  toFun s := (fun i => (s i).1, fun i => (s i).2)
  invFun xy i := (xy.1 i, xy.2 i)
  left_inv s := by funext i; exact Prod.eta _
  right_inv _ := rfl

private theorem meanWords_tape (n : ℕ) (f : List Bool → List Bool → ℝ) :
    meanWords n n f =
      𝔼 s : PairTape n, f (List.ofFn (fun i => (s i).1)) (List.ofFn (fun i => (s i).2)) := by
  let g : BinaryStringPair n → ℝ := fun p => f (List.ofFn p.1) (List.ofFn p.2)
  have h := Finset.expect_product (Finset.univ : Finset (BinaryString n))
    (Finset.univ : Finset (BinaryString n)) g
  rw [Finset.univ_product_univ] at h
  exact h.symm.trans (Fintype.expect_equiv (tapeEquiv n) _ g (fun _ => rfl)).symm

private noncomputable def cut (n i : ℕ) (s : PairTape n) : ℝ :=
  score ((List.ofFn (fun j => (s j).1)).take i)
    ((List.ofFn (fun j => (s j).2)).take (n - i))

private theorem cut_le (n i : ℕ) (hi : i ≤ n) (s : PairTape n) : cut n i s ≤ n := by
  obtain ⟨z, hz, _, he⟩ := (score_spec ((List.ofFn (fun j => (s j).1)).take i)
    ((List.ofFn (fun j => (s j).2)).take (n - i))).1
  have hl := hz.length_le
  simp only [List.length_take, List.length_ofFn] at hl
  unfold cut
  exact_mod_cast (show _ ≤ n by omega)

private theorem cut_diff {n : ℕ} (i : ℕ) (k : Fin n) (s t : PairTape n)
    (h : ∀ j, j ≠ k → s j = t j) :
    |cut n i s - cut n i t| ≤ 2 := by
  have htake (m : ℕ) (f : Bool × Bool → Bool) :
      ∀ j, j ≠ k.val →
        ((List.ofFn (fun x => f (s x))).take m)[j]? =
          ((List.ofFn (fun x => f (t x))).take m)[j]? := by
    intro j hj
    simp only [List.getElem?_take, List.getElem?_ofFn]
    split
    · by_cases hn : j < n
      · rw [dite_eq_left hn, dite_eq_left hn, h ⟨j, hn⟩ (fun he => hj (congrArg Fin.val he))]
      · simp [hn]
    · rfl
  let xs := (List.ofFn (fun j => (s j).1)).take i
  let ys := (List.ofFn (fun j => (s j).2)).take (n - i)
  let us := (List.ofFn (fun j => (t j).1)).take i
  let vs := (List.ofFn (fun j => (t j).2)).take (n - i)
  have hl := score_diff_left (ys := ys) k.val (xs := xs) (us := us)
    (by simp [xs, us]) (htake i Prod.fst)
  have hr := score_diff_left (ys := us) k.val (xs := ys) (us := vs)
    (by simp [ys, vs]) (htake (n - i) Prod.snd)
  rw [score_swap ys us, score_swap vs us] at hr
  change |(score xs ys : ℝ) - score us vs| ≤ 2
  calc
    _ = |((score xs ys : ℝ) - score us ys) + ((score us ys : ℝ) - score us vs)| := by
      congr 1
      ring
    _ ≤ _ := (abs_add_le _ _).trans (by linarith)

open scoped Classical in
private theorem cut_tail (n i : ℕ) (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) :
    (𝔼 s : PairTape n, if ε * n ≤ cut n i s - (𝔼 t, cut n i t) then (1 : ℝ) else 0) ≤
      Real.exp (-(ε ^ 2 / 2) * n) := by
  have hp : (∏ _ : Fin n, (1 : ℝ) / 4) = (Fintype.card (PairTape n) : ℝ)⁻¹ := by
    simp [Fintype.card_prod, Nat.cast_pow, one_div]
  have hm : (∑ s : PairTape n, (∏ _ : Fin n, (1 : ℝ) / 4) * cut n i s) =
      𝔼 s, cut n i s := by
    simp_rw [hp]
    rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul, Finset.mul_sum]
  have h := mcdiarmid_product_general
    (α := fun _ : Fin n => Bool × Bool) (fun _ _ => (1 : ℝ) / 4)
    (fun _ _ => by norm_num)
    (fun _ => by norm_num [Fintype.card_prod])
    (cut n i) (fun _ => 2) (fun _ => by norm_num) (ε * n) (by positivity)
    (fun k s t hst => cut_diff i k s t hst)
  simp only [hm] at h
  have hprob :
      (∑ s ∈ Finset.univ.filter (fun s => ε * n ≤ cut n i s - (𝔼 t, cut n i t)),
        ∏ _ : Fin n, (1 : ℝ) / 4) =
      (𝔼 s : PairTape n, if ε * n ≤ cut n i s - (𝔼 t, cut n i t) then (1 : ℝ) else 0) := by
    simp_rw [hp]
    conv_rhs => rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul, Finset.mul_sum]
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun s _ => by split <;> simp
  rw [hprob] at h
  refine h.trans_eq ?_
  congr 1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [show (n : ℝ) ≠ 0 by positivity]

open scoped Classical in
private theorem meanPrefix_upper (n : ℕ) (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) :
    meanPrefix n ≤ expectedLCSLength n / 2 + ε * n +
      (n : ℝ) * ((n + 1) * Real.exp (-(ε ^ 2 / 2) * n)) := by
  let bad := fun (i : ℕ) (s : PairTape n) =>
    if ε * n ≤ cut n i s - (𝔼 t, cut n i t) then (1 : ℝ) else 0
  let base := expectedLCSLength n / 2 + ε * n
  have hbase : 0 ≤ base := by
    unfold base
    positivity [expectedLCSLength_nonneg n]
  have hbad (i : ℕ) (s : PairTape n) : 0 ≤ bad i s := by
    unfold bad
    split <;> norm_num
  have hpoint (s : PairTape n) :
      (prefixScore n (List.ofFn (fun j => (s j).1)) (List.ofFn (fun j => (s j).2)) : ℝ) ≤
        base + n * ∑ i ∈ Finset.range (n + 1), bad i s := by
    obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup (Finset.range (n + 1))
      (Finset.nonempty_range_iff.mpr (by omega)) (fun i =>
        score ((List.ofFn (fun j => (s j).1)).take i)
          ((List.ofFn (fun j => (s j).2)).take (n - i)))
    have hin : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    change prefixScore n _ _ = _ at he
    rw [he]
    change cut n i s ≤ _
    by_cases h : ε * n ≤ cut n i s - (𝔼 t, cut n i t)
    · have hs : 1 ≤ ∑ i ∈ Finset.range (n + 1), bad i s := by
        have hle := Finset.single_le_sum (f := fun i => bad i s)
          (fun j _ => hbad j s) hi
        simpa only [bad, h, ite_true] using hle
      have hr := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg n)
      linarith [cut_le n i hin s]
    · have hm := mean_cut_le n i hin
      rw [meanWords_tape] at hm
      change 2 * (𝔼 s, cut n i s) ≤ expectedLCSLength n at hm
      have hr : 0 ≤ (n : ℝ) * ∑ i ∈ Finset.range (n + 1), bad i s :=
        mul_nonneg (Nat.cast_nonneg n) (Finset.sum_nonneg fun i _ => hbad i s)
      dsimp only [base]
      linarith
  rw [meanPrefix, meanWords_tape]
  apply (Finset.expect_le_expect fun s _ => hpoint s).trans
  simp only [Finset.expect_add_distrib, Fintype.expect_const, ← Finset.mul_expect,
    Finset.expect_sum_comm]
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
  calc
    _ ≤ ∑ _i ∈ Finset.range (n + 1), Real.exp (-(ε ^ 2 / 2) * n) :=
      Finset.sum_le_sum fun i _ => cut_tail n i hn hε
    _ = _ := by simp [nsmul_eq_mul, Nat.cast_add]

private theorem rate_le_half_constant : rate ≤ C31a / 2 := by
  apply le_of_forall_pos_le_add
  intro ε hε
  have hδ : 0 < ε ^ 2 / 2 := by positivity
  have hExp : Filter.Tendsto
      (fun n : ℕ => (n : ℝ) * Real.exp (-(ε ^ 2 / 2) * n)) Filter.atTop (nhds 0) := by
    have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (ε ^ 2 / 2) hδ
    simpa only [Real.rpow_one, Function.comp_def] using
      h.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hExp' : Filter.Tendsto
      (fun n : ℕ => Real.exp (-(ε ^ 2 / 2) * n)) Filter.atTop (nhds 0) := by
    have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 (ε ^ 2 / 2) hδ
    simpa only [Real.rpow_zero, one_mul, Function.comp_def] using
      h.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hleft : Filter.Tendsto (fun n : ℕ => rate - 15 / (n : ℝ)) Filter.atTop (nhds rate) := by
    simpa only [sub_zero] using
      tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (15 : ℝ))
  have hright : Filter.Tendsto
      (fun n : ℕ => normalizedExpectedLCS n / 2 + ε +
        ((n : ℝ) + 1) * Real.exp (-(ε ^ 2 / 2) * n)) Filter.atTop (nhds (C31a / 2 + ε)) := by
    have h := tendsto_binaryChvatalSankoffConstant chvatalSankoffLimitExists_holds
    simpa only [add_mul, one_mul, add_zero] using
      ((h.div_const 2).add_const ε).add (hExp.add hExp')
  apply le_of_tendsto_of_tendsto hleft hright
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  have h := (meanPrefix_lower n).trans (meanPrefix_upper n hn hε)
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hne : (n : ℝ) ≠ 0 := hpos.ne'
  rw [normalizedExpectedLCS, ite_eq_right hn.ne']
  apply (le_of_mul_le_mul_right _ hpos)
  convert h using 1 <;> field_simp

/-- **Dančík's lower bound for the binary Chvátal–Sankoff constant.** The binary
Chvátal–Sankoff constant $\gamma$ satisfies $0.773911 \le \gamma$, where $\gamma$ is the limit
inferior, as $n \to \infty$, of $\mathbb{E}[L_n]/n$ and $L_n$ is the length of a longest common
subsequence of two independent uniformly random binary strings of length $n$.

Source: Dančík (1994), catalogue computer-assisted lower bound `0.773911`.
This module proves the bound using an independent kernel-checked certificate on all 16,384 pairs of seven-bit buffers (128 states per buffer, distinct from Dančík's original 931-state automaton). -/
public theorem dancikLowerBound_wanted : dancikLowerBound
    := by
  unfold dancikLowerBound
  linarith only [rate_le_half_constant]

end
end MathlibExt.Combinatorics.BinaryChvatalSankoffWanted

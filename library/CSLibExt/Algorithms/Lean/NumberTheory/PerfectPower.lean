/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Data.Nat.NthRoot.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Algebra.Order.Monoid.Unbundled.MinMax

/-!
# Perfect-power detection by integer roots

For a natural number `n ≥ 2`, a representation `a ^ b = n` with `a, b ≥ 2` must have
`b ≤ n.log2`. Test the exponents from `n.log2` down to `2`, looking for a floor root whose
`b`-th power is `n`.

Write `ℓ = n.log2 + 1`. Each binary search bisects `[0, 2 ^ ℓ)` exactly `ℓ` times. The
search and the final equality test use powers capped at `n + 1`, with one multiplication
and one comparison per exponent step. The half-open search intervals stay inside the
initial interval, so trial bases, including the final root, are below `2 ^ ℓ`. Even the
products before capping are below `2 ^ (2 * ℓ)`. Apart from those products, the data are
bounded by `2 ^ ℓ`, including the exclusive upper endpoint. This gives a cubic bound in
`ℓ` on the number of arithmetic and comparison operations on `O(ℓ)`-bit numbers. `TimeM`
counts these operations, not structural recursion bookkeeping (pattern matching and
predecessor extraction), branching itself or recording the costs. This is a word-operation
model, not a bit-complexity bound.

## References

* Manindra Agrawal, Neeraj Kayal, and Nitin Saxena, *PRIMES is in P*, Annals of Mathematics
  160 (2004), no. 2, 781–793, §4, step 1 (p. 784), and §5, proof of Theorem 5.1 (p. 789).
  The paper specifies the perfect-power test and cites its bit complexity; the bounds here
  are for the binary-search implementation below.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.PerfectPower

open TimeM

-- Compute the exponent limit and the initial exclusive upper endpoint together.
private def setup (n : ℕ) : TimeM ℕ (ℕ × ℕ) :=
  if h : 2 ≤ n then do
    let p ← setup (n / 2)
    tick 4 -- comparison, halving, increment, doubling
    pure (p.1 + 1, 2 * p.2)
  else do
    tick 1
    pure (0, 2)
termination_by n
decreasing_by exact Nat.log2_terminates n h

private theorem setup_spec (n : ℕ) :
    setup n = ⟨(n.log2, 2 ^ (n.log2 + 1)), 4 * n.log2 + 1⟩ := by
  rw [setup, Nat.log2_def n]
  split
  next h =>
    rw [setup_spec (n / 2)]
    simp only [tick, pow_succ, Nat.mul_comm 2]
    congr 1
  next => rfl
termination_by n
decreasing_by exact Nat.log2_terminates n ‹2 ≤ n›

private def cappedPow (cap a : ℕ) : ℕ → TimeM ℕ ℕ
  | 0 => pure 1
  | b + 1 => do
    let p ← cappedPow cap a b
    tick 2 -- multiplication and comparison with the cap
    pure (min cap (p * a))

private theorem cappedPow_spec {cap : ℕ} (hcap : 1 ≤ cap) (a b : ℕ) :
    cappedPow cap a b = ⟨min cap (a ^ b), 2 * b⟩ := by
  induction b with
  | zero =>
    change (⟨1, 0⟩ : TimeM ℕ ℕ) = _
    simp [min_eq_right hcap]
  | succ b ih =>
    rw [cappedPow, ih]
    change (⟨min cap (min cap (a ^ b) * a), 2 * b + 2⟩ : TimeM ℕ ℕ) =
      ⟨min cap (a ^ (b + 1)), 2 * (b + 1)⟩
    rw [Nat.mul_add, pow_succ, ← min_mul_mul_right, ← min_assoc]
    by_cases ha : a = 0
    · simp [ha]
    · have h : cap ≤ cap * a := by
        simpa using Nat.mul_le_mul_left cap (show 1 ≤ a by omega)
      rw [min_eq_left h]

-- The interval [lo, hi) has width 2^k; keep the half containing the floor root.
private def bisect (cap b : ℕ) : ℕ → ℕ → ℕ → TimeM (ℕ × ℕ) ℕ
  | 0, lo, _ => pure lo
  | k + 1, lo, hi => do
    let mid := lo + (hi - lo) / 2
    let p := cappedPow cap mid b
    tick (1, p.time + 4) -- probe; subtraction, halving, addition, comparison
    if p.ret < cap then bisect cap b k mid hi else bisect cap b k lo mid

private theorem bisect_spec (n b : ℕ) (hb : b ≠ 0) (k lo hi : ℕ)
    (hwidth : hi = lo + 2 ^ k) (hlo : lo ≤ Nat.nthRoot b n)
    (hhi : Nat.nthRoot b n < hi) :
    bisect (n + 1) b k lo hi = ⟨Nat.nthRoot b n, (k, (2 * b + 4) * k)⟩ := by
  induction k generalizing lo hi with
  | zero =>
    have : lo = Nat.nthRoot b n := by simp only [pow_zero] at hwidth; omega
    change (⟨lo, (0, 0)⟩ : TimeM (ℕ × ℕ) ℕ) = _
    simp [this]
  | succ k ih =>
    have hmid : lo + (hi - lo) / 2 = lo + 2 ^ k := by
      rw [hwidth, pow_succ]
      omega
    have hhi' : hi = (lo + 2 ^ k) + 2 ^ k := by
      simpa [pow_succ, Nat.mul_two, Nat.add_assoc] using hwidth
    rw [bisect, hmid]
    dsimp only
    rw [cappedPow_spec (Nat.succ_pos n)]
    change (⟨_, _⟩ : TimeM (ℕ × ℕ) ℕ) = _
    have htest : min (n + 1) ((lo + 2 ^ k) ^ b) < n + 1 ↔ lo + 2 ^ k ≤ Nat.nthRoot b n := by
      rw [Nat.le_nthRoot_iff hb]
      omega
    simp only [htest]
    split
    · rename_i h
      rw [ih _ _ hhi' h hhi]
      simp [Nat.mul_succ, Nat.add_comm]
    · rename_i h
      rw [ih _ _ rfl hlo (Nat.lt_of_not_ge h)]
      simp [Nat.mul_succ, Nat.add_comm]

private theorem root_lt_upper (n b : ℕ) (hb : b ≠ 0) :
    Nat.nthRoot b n < 2 ^ (n.log2 + 1) := by
  rw [Nat.nthRoot_lt_iff hb]
  exact Nat.lt_log2_self.trans_le (Nat.le_self_pow hb _)

/-- **Binary search for an integer root.** `bisectRoot n b` returns the floor of the `b`-th root
of the natural number `n` for `b > 0`; at `b = 0` it returns `1` without a search. Its first cost
counts trial powers and its second counts arithmetic and comparison operations, including setup
and the zero-exponent test. Powers are evaluated with cap `n + 1`. -/
public def bisectRoot (n b : ℕ) : TimeM (ℕ × ℕ) ℕ := do
  tick (0, 1)
  if b = 0 then pure 1 else
    let p := setup n
    tick (0, p.time + 2) -- n + 1 and the number of bisections
    bisect (n + 1) b (p.ret.1 + 1) 0 p.ret.2

private def scan (n k upper : ℕ) : ℕ → TimeM (ℕ × ℕ) Bool
  | 0 | 1 => pure false
  | b + 2 => do
    let exponent := b + 2
    let cap := n + 1
    let r := bisect cap exponent k 0 upper
    let p := cappedPow cap r.ret exponent
    tick (1, r.time.2 + p.time + 3) -- form the exponent and cap, and compare for equality
    if p.ret = n then pure true else
      tick (0, 1) -- form the next exponent
      scan n k upper (b + 1)

/-- **Perfect-power detector.** On a natural number `n`, scan exponents from `n.log2` down to `2`.
Return `true` at the first floor root whose power is exactly `n`, and `false` if none is found
(in particular, if the exponent range is empty). The first cost counts root computations; the
second counts arithmetic and comparison operations, including computing the exponent limit,
setting up the search interval, forming each tested exponent and testing the final power for each
root. When a test fails, it also charges for forming the next exponent. -/
public def detect (n : ℕ) : TimeM (ℕ × ℕ) Bool := do
  let p := setup n
  tick (0, p.time + 1) -- the number of bisections
  scan n (p.ret.1 + 1) p.ret.2 p.ret.1

private theorem scan_spec (n m : ℕ) :
    (scan n (n.log2 + 1) (2 ^ (n.log2 + 1)) m).ret = true ↔
      ∃ b : ℕ, 2 ≤ b ∧ b ≤ m ∧ (Nat.nthRoot b n) ^ b = n := by
  induction m using Nat.twoStepInduction with
  | zero => simp [scan]
  | one => simp [scan, show ¬ ∃ b : ℕ, 2 ≤ b ∧ b ≤ 1 ∧ (Nat.nthRoot b n) ^ b = n by omega]
  | more b _ ih =>
    have hb : b + 2 ≠ 0 := by omega
    rw [scan]
    dsimp only
    rw [bisect_spec n (b + 2) hb _ _ _ (Nat.zero_add _).symm (Nat.zero_le _)
      (root_lt_upper n _ hb), cappedPow_spec (Nat.succ_pos n)]
    simp only [TimeM.ret_bind]
    have heq : min (n + 1) ((Nat.nthRoot (b + 2) n) ^ (b + 2)) = n ↔
        (Nat.nthRoot (b + 2) n) ^ (b + 2) = n := by omega
    split
    · rename_i h
      exact ⟨fun _ => ⟨b + 2, by omega, le_rfl, heq.mp h⟩, fun _ => rfl⟩
    · rename_i h
      rw [TimeM.ret_bind, ih]
      constructor
      · rintro ⟨j, hj, hjb, hp⟩
        exact ⟨j, hj, by omega, hp⟩
      · rintro ⟨j, hj, hjb, hp⟩
        have hj' : j ≠ b + 2 := by
          rintro rfl
          exact h (heq.mpr hp)
        exact ⟨j, hj, by omega, hp⟩

private theorem scan_cost (n m limit : ℕ) (hm : m ≤ limit) :
    let ℓ := n.log2 + 1
    let r := scan n ℓ (2 ^ ℓ) m
    r.time.1 ≤ m ∧ r.time.2 ≤ ((2 * limit + 4) * ℓ + 2 * limit + 4) * m := by
  induction m using Nat.twoStepInduction with
  | zero => simp [scan]
  | one => simp [scan]
  | more b _ ih =>
    dsimp only
    have hb : b + 2 ≠ 0 := by omega
    rw [scan]
    dsimp only
    rw [bisect_spec n (b + 2) hb _ _ _ (Nat.zero_add _).symm (Nat.zero_le _)
      (root_lt_upper n _ hb), cappedPow_spec (Nat.succ_pos n)]
    have hstep : (2 * (b + 2) + 4) * (n.log2 + 1) + 2 * (b + 2) + 4 ≤
        (2 * limit + 4) * (n.log2 + 1) + 2 * limit + 4 := by
      have := Nat.mul_le_mul_right (n.log2 + 1) (show 2 * (b + 2) + 4 ≤ 2 * limit + 4 by omega)
      omega
    have hrec := ih (show b + 1 ≤ limit by omega)
    simp only [TimeM.time_bind, TimeM.time_tick, Prod.fst_add, Prod.snd_add]
    rw [Nat.mul_succ ((2 * limit + 4) * (n.log2 + 1) + 2 * limit + 4) (b + 1)]
    split
    · simp only [TimeM.time_pure, Prod.fst_zero, Prod.snd_zero, Nat.add_zero]
      omega
    · simp only [TimeM.time_bind, TimeM.time_tick, Prod.fst_add, Prod.snd_add, Nat.zero_add]
      exact ⟨by omega, by omega⟩

/-- **Perfect-power detection by integer roots.** For a natural number `n ≥ 2`, every
representation `a ^ b = n` with natural `a, b ≥ 2` has `b ≤ n.log2 = ⌊log₂ n⌋`. Such a
representation exists if and only if some `2 ≤ b ≤ n.log2` has `(Nat.nthRoot b n) ^ b = n`,
where `Nat.nthRoot b n` is the floor root. An empty exponent range has no witness.

`detect n` returns `true` exactly when the bounded root test succeeds. With `ℓ = n.log2 + 1`
and `m = n.log2`, it computes at most `m` roots and charges at most
`4 * m + 2 + ((2 * m + 4) * ℓ + 2 * m + 4) * m` arithmetic and comparison operations,
including forming each tested exponent and, after a failed test, the next exponent.
For each exponent in range, `bisectRoot n b` returns the floor root after exactly `ℓ` trial
powers, not counting the subsequent equality test. For any trial or final base `a < 2 ^ ℓ`,
even the product `min (n + 1) (a ^ j) * a` before capping fits in `2 * ℓ` bits, for every
natural `j`.

Source: Manindra Agrawal, Neeraj Kayal, and Nitin Saxena, *PRIMES is in P*, §4, step 1
(p. 784), and §5, proof of Theorem 5.1 (p. 789). The explicit counts are for this implementation. -/
public theorem perfectPower_detection {n : ℕ} (hn : 2 ≤ n) :
    let m := n.log2
    let ℓ := m + 1
    (∀ a b : ℕ, 2 ≤ a → 2 ≤ b → a ^ b = n → b ≤ m) ∧
    ((∃ a b : ℕ, 2 ≤ a ∧ 2 ≤ b ∧ a ^ b = n) ↔
      ∃ b : ℕ, 2 ≤ b ∧ b ≤ m ∧ (Nat.nthRoot b n) ^ b = n) ∧
    ((detect n).ret = true ↔ ∃ b : ℕ, 2 ≤ b ∧ b ≤ m ∧ (Nat.nthRoot b n) ^ b = n) ∧
    (detect n).time.1 ≤ m ∧
    (detect n).time.2 ≤ 4 * m + 2 + ((2 * m + 4) * ℓ + 2 * m + 4) * m ∧
    (∀ b : ℕ, 2 ≤ b → b ≤ m →
      (bisectRoot n b).ret = Nat.nthRoot b n ∧ (bisectRoot n b).time.1 = ℓ) ∧
    (∀ a : ℕ, a < 2 ^ ℓ → ∀ j : ℕ, min (n + 1) (a ^ j) * a < 2 ^ (2 * ℓ)) := by
  dsimp only
  have hbound (a b : ℕ) (ha : 2 ≤ a) (_hb : 2 ≤ b) (he : a ^ b = n) : b ≤ n.log2 := by
    apply (Nat.le_log2 (by omega : n ≠ 0)).2
    exact (Nat.pow_le_pow_left ha _).trans_eq he
  have hscan := scan_cost n n.log2 n.log2 le_rfl
  have hdetect : detect n =
      let r := scan n (n.log2 + 1) (2 ^ (n.log2 + 1)) n.log2
      ⟨r.ret, (r.time.1, 4 * n.log2 + 2 + r.time.2)⟩ := by
    rw [detect, setup_spec]
    apply TimeM.ext
    · rfl
    · apply Prod.ext
      · exact Nat.zero_add _
      · rfl
  refine ⟨hbound, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · rintro ⟨a, b, ha, hb, he⟩
      refine ⟨b, hb, hbound a b ha hb he, ?_⟩
      rw [← he, Nat.nthRoot_pow (by omega : b ≠ 0)]
    · rintro ⟨b, hb, -, he⟩
      refine ⟨Nat.nthRoot b n, b, ?_, hb, he⟩
      by_contra! h
      have hle : (Nat.nthRoot b n) ^ b ≤ 1 ^ b := Nat.pow_le_pow_left (by omega) _
      have : n ≤ 1 := by simpa only [he, one_pow] using hle
      omega
  · rw [hdetect]
    exact scan_spec n n.log2
  · rw [hdetect]
    exact hscan.1
  · rw [hdetect]
    exact Nat.add_le_add_left hscan.2 _
  · intro b hb _
    have hb' : b ≠ 0 := by omega
    rw [bisectRoot, setup_spec]
    simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick, Prod.fst_add,
      Nat.zero_add, ite_eq_right hb']
    rw [bisect_spec n b hb' _ _ _ (Nat.zero_add _).symm (Nat.zero_le _) (root_lt_upper n b hb')]
    exact ⟨rfl, rfl⟩
  · intro a ha j
    have hn' : n + 1 ≤ 2 ^ (n.log2 + 1) := Nat.lt_log2_self
    calc
      min (n + 1) (a ^ j) * a ≤ 2 ^ (n.log2 + 1) * a :=
        Nat.mul_le_mul_right _ ((min_le_left _ _).trans hn')
      _ < 2 ^ (n.log2 + 1) * 2 ^ (n.log2 + 1) :=
        Nat.mul_lt_mul_of_pos_left ha (Nat.two_pow_pos _)
      _ = 2 ^ (2 * (n.log2 + 1)) := by rw [← pow_add, Nat.two_mul]

end Cslib.Algorithms.Lean.PerfectPower

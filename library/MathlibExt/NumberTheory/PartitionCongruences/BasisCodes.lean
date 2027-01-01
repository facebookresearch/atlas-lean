/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PartitionCongruences.CheckedAverage
public import MathlibExt.NumberTheory.PartitionCongruences.ElevenPrefixes
import Mathlib.Tactic

/-!
# Packed inputs for the finite checks

The twisted input needs coefficients through the level times the
last pivot. The basis used in the elimination needs only the pivot
degrees themselves.
-/

open PowerSeries UpperHalfPlane

namespace MathlibExt.PartitionCongruences.Packed

/-- Packed basis series for level eleven using the four stored prefixes of length 628. -/
@[expose] public def elevenCode (n m : ℕ) :=
  if m < 2 then 1 else
    times 11 n
      (match (m - 2) % 5 with
      | 0 => firstBlock
      | 1 => secondBlock
      | 2 => minus 11 n (power 11 n firstBlock 2) secondBlock
      | 3 => fifthBlock
      | _ => sixthBlock)
      (power 11 n fifthBlock ((m - 2) / 5))

/-- Precision for the input of the average. -/
@[expose] public def precision (p : ℕ) := p * (depth p + 1) + 1

/-- Check one transformed row, with twist prefix `t` and basis
prefixes `b n m` at precision `n` and pole index `m`. -/
@[expose] public def row (p t : ℕ) (b : ℕ → ℕ → ℕ) (e m : ℕ) :=
  let x := b (precision p) m
  let y := if e = 1 then times p (precision p) t x else x
  check p e m (b (depth p + 1)) (depth p) 1 (pick p (depth p + 1) p y)

/-- Check both twists over `l` consecutive inputs starting at `m`. -/
@[expose] public def rows (f : ℕ → ℕ → Bool) (m : ℕ) : ℕ → Bool
  | 0 => true
  | l + 1 => rows f m l && f 0 (m + l) && f 1 (m + l)

variable {f : ℕ → ℕ → Bool} {i j k : ℕ}

/-- Two consecutive passing blocks check the combined interval. -/
public theorem rows_add (ha : rows f i j = true) (hb : rows f (i + j) k = true) :
    rows f i (j + k) = true := by
  induction k with
  | zero => exact ha
  | succ k ih =>
    rw [rows, Bool.and_eq_true, Bool.and_eq_true] at hb
    rw [← Nat.add_assoc, rows, Bool.and_eq_true, Bool.and_eq_true, ← Nat.add_assoc]
    exact ⟨⟨ih hb.1.1, hb.1.2⟩, hb.2⟩

private theorem get_row (h : rows f i k = true) {e m : ℕ}
    (he : e ≤ 1) (hi : i ≤ m) (hm : m < i + k) : f e m = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [rows, Bool.and_eq_true, Bool.and_eq_true] at h
    by_cases hj : m < i + k
    · exact ih h.1.1 hj
    rw [show m = i + k by omega]
    rcases show e = 0 ∨ e = 1 by omega with rfl | rfl
    · exact h.1.2
    · exact h.2

variable {p t : ℕ} [Fact p.Prime] {b : ℕ → ℕ → ℕ} {F : ℕ → ℍ → ℂ} {A : ℕ → ℂ⟦X⟧}

/-- For a family over the local ring at a supported prime satisfying
the twist conditions, assume a certified twist prefix at full precision
and basis prefixes at every precision up to it. Passing the initial
twisted row and both twists at each allowed positive index below
the cutoff gives the finite base. -/
public theorem base_of_rows (hp : Supported p) (hs : Twist p) (h : Family (integral p) p F A)
    (ht : Jet p (precision p) t (X ^ ((p ^ 2 - 1) / 24) * etaUnit (p ^ 2)))
    (hb : ∀ n ≤ precision p, ∀ m, Jet p n (b n m) (A m))
    (h₀ : row p t b 1 0 = true)
    (hr : rows (row p t b) (start p) (p * width p) = true) : Base p F := by
  have : Fact (p ≤ 11) := ⟨by rcases hp with rfl | rfl | rfl <;> decide⟩
  have hn : precision p ≤ 650 := by rcases hp with rfl | rfl | rfl <;> decide
  have hd : depth p + 1 ≤ precision p := by rcases hp with rfl | rfl | rfl <;> decide
  intro e m he hi hm
  have hr' : row p t b e m = true := by
    rcases hi with ⟨rfl, rfl⟩ | hj
    · exact h₀
    · exact get_row hr he hj hm
  refine checked_average hp hs h he hi hm (fun j _ ↦ hb _ hd j) ?_ hr'
  apply Jet.sample (n := precision p) p
  · rcases show e = 0 ∨ e = 1 by omega with rfl | rfl
    · rw [pow_zero, one_mul, ite_eq_right (by decide : (0 : ℕ) ≠ 1)]
      exact hb _ le_rfl m
    · rw [pow_one, ite_eq_left rfl]
      exact ht.mul (hb _ le_rfl m) hn
  · exact fun i hi ↦ Nat.lt_succ_of_le (Nat.mul_le_mul_left p hi.le)

/-- Compute the `m`th power of `X * etaUnit p ^ r` modulo `p²`
for primes `p ≤ 11` and prefix lengths `n ≤ 650`. -/
@[expose] public def powerCode (p r n m : ℕ) :=
  power p n (shift p n 1 (power p n (etaCode p n p) r)) m

/-- At primes through eleven and precisions at most 650, the power
code represents the corresponding power series modulo the prime square. -/
public theorem power_jet [Fact (p ≤ 11)] (r : ℕ) {n : ℕ} (hn : n ≤ 650) (m : ℕ) :
    Jet p n (powerCode p r n m) (powers p r m) :=
  (((eta_jet hn p).pow r hn).up 1).pow m hn

open Eleven

attribute [local instance] primeEleven
local instance levelBound : Fact ((11 : ℕ) ≤ 11) := ⟨le_rfl⟩

/-- Given the four certified inputs at eleven, the packed code
represents the family series at every precision at most 628. -/
public theorem eleven_jet {x y : ℂ⟦X⟧} (hx : Jet 11 628 firstBlock x)
    (hy : Jet 11 628 secondBlock y)
    (ht : Jet 11 628 fifthBlock (X ^ 5 * etaUnit 11 ^ 12))
    (hu : Jet 11 628 sixthBlock sixthSeries) {n : ℕ} (hn : n ≤ 628) (m : ℕ) :
    Jet 11 n (elevenCode n m) (series x y m) := by
  have hn' : n ≤ 650 := by omega
  unfold elevenCode series blocks
  split
  · exact Jet.one
  · refine Jet.mul ?_ ((ht.shorten hn).pow _ hn') hn'
    have hr : (m - 2) % 5 < 5 := Nat.mod_lt _ (by decide)
    generalize (m - 2) % 5 = r at hr ⊢
    interval_cases r
    · exact hx.shorten hn
    · exact hy.shorten hn
    · exact ((hx.shorten hn).pow 2 hn').sub (hy.shorten hn)
    · exact ht.shorten hn
    · exact hu.shorten hn

end MathlibExt.PartitionCongruences.Packed

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PartitionCongruences.PackedUnits
import Mathlib.Tactic

/-!
# Packing the Euler series

For a generalized pentagonal number `n = k(3k - 1)/2`, the square
root of `24n + 1` is `|6k - 1|`. This gives a single candidate for
`|k|` with two possible signs. Test both signs before writing a
nonzero coefficient.
-/

open PowerSeries MetaMathlibExt

namespace MathlibExt.PartitionCongruences.Packed

/-- A coefficient computed from the two possible pentagonal indices,
with minus one represented by `p²-1`. -/
@[expose] public def eulerDigit (p n : ℕ) : ℕ :=
  let k := (Nat.sqrt (24 * n + 1) + 1) / 6
  let pent (j : ℤ) := (j * (3 * j - 1) / 2).toNat
  if pent k = n ∨ pent (- (k : ℤ)) = n then (p ^ 2 - 1) ^ k else 0

private theorem candidate (k : ℤ) :
    (Nat.sqrt (24 * pentagonal k + 1) + 1) / 6 = k.natAbs := by
  have he : 24 * pentagonal k + 1 = (6 * k - 1).natAbs ^ 2 := by
    zify
    rw [sq_abs]
    linear_combination 12 * two_mul_natCast_pentagonal k
  rw [he, Nat.sqrt_eq']
  omega

variable {p : ℕ} [Fact p.Prime]

private theorem sign (k : ℕ) : Residue p ((p ^ 2 - 1) ^ k) ((-1) ^ k) := by
  induction k with
  | zero => simpa using Residue.cast (p := p) 1
  | succ k ih => rw [pow_succ, pow_succ]; exact ih.mul Residue.minus_one

private theorem euler_digit (n : ℕ) :
    Residue p (eulerDigit p n) (coeff n (pentagonalSeries ℂ)) := by
  by_cases hn : n ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := hn
    have hm : (k.natAbs : ℤ) = k ∨ -(k.natAbs : ℤ) = k := by omega
    have ht : pentagonal k.natAbs = pentagonal k ∨ pentagonal (-(k.natAbs : ℤ)) = pentagonal k :=
      hm.imp (congrArg pentagonal) (congrArg pentagonal)
    simp only [eulerDigit, ← pentagonal_def, candidate, ht, ↓reduceIte,
      coeff_pentagonalSeries_pentagonal, Int.coe_negOnePow]
    exact sign _
  · rw [coeff_pentagonalSeries_eq_zero _ hn]
    have ht (k : ℤ) : pentagonal k ≠ n := fun h ↦ hn ⟨k, h⟩
    simp only [eulerDigit, ← pentagonal_def, ht, or_self, ↓reduceIte]
    simpa using Residue.cast (p := p) 0

/-- The first `n` pentagonal series coefficients reduced and packed. -/
@[expose] public def eulerCode (p n : ℕ) := write p n (eulerDigit p)

/-- For primes through eleven the packed pentagonal coefficients
give a prefix of the Euler series modulo `p²`. -/
public theorem euler_jet [Fact (p ≤ 11)] (n : ℕ) :
    Jet p n (eulerCode p n) (pentagonalSeries ℂ) :=
  Jet.of_write fun i _ ↦ euler_digit i

/-- Compute a prefix of `etaUnit d` modulo `p²` for primes `p ≤ 11`,
nonzero `d` and prefix lengths `n ≤ 650`, using ten Newton steps. -/
@[expose] public def etaCode (p n d : ℕ) :=
  times p n (dilate p n d (eulerCode p n)) (invert p n (eulerCode p n) 10)

/-- At any nonzero level `d`, the code represents `etaUnit d` at
primes through eleven for prefix lengths at most 650. -/
public theorem eta_jet [Fact (p ≤ 11)] {n : ℕ} (hn : n ≤ 650) (d : ℕ) [NeZero d] :
    Jet p n (etaCode p n d) (etaUnit d) :=
  ((euler_jet n).expand (NeZero.ne d)).mul ((euler_jet n).inv hn euler_lead) hn

end MathlibExt.PartitionCongruences.Packed

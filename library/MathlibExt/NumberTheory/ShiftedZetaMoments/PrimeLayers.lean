/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ShiftedZetaMoments.Scales
public import MathlibExt.NumberTheory.ShiftedZetaMoments.Block
import MathlibExt.NumberTheory.PrimeCounting.PrimeReciprocalBounds

/-!
# Partition by logarithmic level

Between consecutive levels take the difference of the two sets of primes. For positive
parameters the resulting layers are disjoint and the sum of reciprocal primes in each
layer is at most 128. At a terminal level below 32 the primes left over form a subset
of a fixed finite set.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.ShiftedZetaMoments

open Finset

/-- The primes up to the exponential of the level at index `j`. -/
noncomputable def levelPrimes (b : ℕ) (L : ℝ) (j : ℕ) : Finset ℕ :=
  Nat.primesLE ⌊Real.exp (level b L j)⌋₊

/-- Primes above the cutoff at `j+1` and at most the cutoff at `j`. -/
noncomputable def primeLayer (b : ℕ) (L : ℝ) (j : ℕ) : Finset ℕ :=
  levelPrimes b L j \ levelPrimes b L (j + 1)

variable {b i j J : ℕ} {L : ℝ}

/-- For positive `b` and `L` the prime sets are nested in decreasing order, by
`Nat.primesLE_mono` and the decrease of the levels. -/
theorem levelPrimes_antitone (hb : 0 < b) (hL : 0 < L) : Antitone (levelPrimes b L) :=
  fun _ _ hij => Nat.primesLE_mono (Nat.floor_mono (Real.exp_le_exp.mpr
    (level_antitone hb hL hij)))

/-- For positive parameters the layers over any finite index set are pairwise disjoint. -/
theorem layers_disjoint (hb : 0 < b) (hL : 0 < L) (s : Finset ℕ) :
    (s : Set ℕ).PairwiseDisjoint (primeLayer b L) := by
  have hd {i j : ℕ} (h : i < j) : Disjoint (primeLayer b L i) (primeLayer b L j) := by
    exact disjoint_sdiff.symm.mono_right (sdiff_subset.trans (levelPrimes_antitone hb hL h))
  intro i _ j _ h
  exact h.lt_or_gt.elim hd (fun h => (hd h).symm)

/-- A layer is disjoint from the union of the subsequent layers up to but excluding `J`
for positive parameters, by `disjoint_sdiff` and `levelPrimes_antitone`. -/
theorem disjoint_later (hb : 0 < b) (hL : 0 < L) (j J : ℕ) :
    Disjoint (primeLayer b L j) ((Ico (j + 1) J).biUnion (primeLayer b L)) := by
  apply disjoint_sdiff.symm.mono_right
  intro p hp
  obtain ⟨i, hi, hp⟩ := mem_biUnion.mp hp
  exact levelPrimes_antitone hb hL (mem_Ico.mp hi).1 (sdiff_subset hp)

/-- For positive parameters the sum of the reciprocal primes in any layer is at most
128, by `Nat.sum_primesLE_sdiff_inv_le_log_div` at ratio sixteen of logarithms. -/
theorem layer_reciprocal (hb : 0 < b) (hL : 0 < L) (j : ℕ) :
    ∑ p ∈ primeLayer b L j, (p : ℝ)⁻¹ ≤ 128 := by
  have hx := level_pos hb hL j
  refine (Nat.sum_primesLE_sdiff_inv_le_log_div
    (Real.one_lt_exp_iff.mpr (level_pos hb hL (j + 1))) (Real.one_le_exp_iff.mpr hx.le)).trans ?_
  rw [Real.log_exp, Real.log_exp, level_succ, div_le_iff₀ (by positivity)]
  linarith

/-- For `i ≤ J` and positive parameters, a block on all primes up to the cutoff at `i`
is the sum over the layers from `i` through `J-1` plus the block left at `J`. -/
theorem block_split (hb : 0 < b) (hL : 0 < L) (h : i ≤ J) (c : ℕ → ℂ) (t : ℝ) :
    block c (levelPrimes b L i) t =
      (∑ j ∈ Ico i J, block c (primeLayer b L j) t) + block c (levelPrimes b L J) t := by
  induction J, h using Nat.le_induction with
  | base => simp
  | succ J h ih =>
    rw [sum_Ico_succ_top h, add_assoc, ih]
    exact congrArg (_ + ·) (sum_sdiff (levelPrimes_antitone hb hL (Nat.le_succ J))).symm

end MathlibExt.NumberTheory.ShiftedZetaMoments

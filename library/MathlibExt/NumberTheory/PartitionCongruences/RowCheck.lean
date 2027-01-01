/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PartitionCongruences.FiniteSlope
public import MathlibExt.NumberTheory.PartitionCongruences.PackedSeries
import Mathlib.Tactic

/-!
# Checking a finite row in Fourier order

At the current pivot, test divisibility only when the principal part
estimate does not suffice. Subtract the multiple specified by the
pivot digit and continue with the next degree. The index placed at
each pivot is determined by `indexAt`.
-/

open PowerSeries Finset

namespace MathlibExt.PartitionCongruences.Packed

/-- The Boolean test at one index. Either the supplied bound suffices,
or the required exponent is at most two and the digit passes. -/
@[expose] public def cell (p e m n r : ℕ) : Bool :=
  let k := needed p e m n
  decide (k ≤ supplied p e m n) || (decide (k ≤ 2) && decide (r % p ^ k = 0))

/-- Subtract `c` times the prefix `y` from the prefix `x`, reducing the
first `n` digits modulo the square of the positive level. -/
@[expose] public def remove (p n x c y : ℕ) :=
  write p n fun i ↦ digit x i + (p ^ 2 - 1) * (c * digit y i)

/-- Starting at degree `i`, perform the indicated number of pivot
tests and removals with the supplied basis prefixes and row `x`. -/
@[expose] public def check (p e m : ℕ) (B : ℕ → ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | l + 1, i, x =>
    let j := indexAt p i
    let r := digit x i
    cell p e m j r && check p e m B l (i + 1) (remove p (depth p + 1) x r (B j))

variable {p : ℕ} [Fact p.Prime] {e m j n i x y r : ℕ} {c : ℂ} {a b : ℂ⟦X⟧}

/-- At prime level a successful cell test and a representative
modulo the prime square give the required divisibility if the
supplied bound holds. -/
public theorem cell_bound (he : cell p e m j r = true) (hr : Residue p r c)
    (hc : Multiple p (supplied p e m j) c) : Multiple p (needed p e m j) c := by
  simp only [cell, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at he
  rcases he with h | ⟨hk, hd⟩
  · exact hc.mono h
  · exact hr.multiple hk (Nat.dvd_of_mod_eq_zero hd)

/-- For primes through eleven, removal using a representative of
the scalar produces a certificate for the linear combination. -/
public theorem Jet.remove [Fact (p ≤ 11)] (ha : Jet p n x a) (hb : Jet p n y b)
    (hc : Residue p r c) : Jet p n (Packed.remove p n x r y) (a - C c * b) := by
  refine of_write fun i hi ↦ ?_
  rw [map_sub, coeff_C_mul, sub_eq_add_neg]
  exact (ha i hi).2.add (hc.mul (hb i hi).2).neg

variable {A : ℕ → ℂ⟦X⟧} {u : ℕ → ℂ} {s : Finset ℕ}

/-- The remaining linear combination of family members whose
Fourier pivots have degree at least `i`. -/
@[expose] public noncomputable def rest (p i : ℕ) (s : Finset ℕ) (A : ℕ → ℂ⟦X⟧) (u : ℕ → ℂ) :=
  ∑ j ∈ s, if i ≤ degree p j then C (u j) * A j else 0

private theorem rest_coeff (hi : 0 < i) (hj : indexAt p i ∈ s)
    (hs : ∀ j ∈ s, start p ≤ j) (ha : ∀ j ∈ s, Pivot (integral p) (degree p j) (A j)) :
    coeff i (rest p i s A u) = u (indexAt p i) := by
  rw [rest, map_sum, sum_eq_single_of_mem _ hj]
  · have hl := (ha _ hj).lead
    rw [(index_degree p hi).2] at hl
    rw [ite_eq_left (index_degree p hi).2.ge, coeff_C_mul, hl, mul_one]
  intro j hj' hne
  by_cases he : i ≤ degree p j
  · have hl : i < degree p j := lt_of_le_of_ne he fun e ↦ hne
      (degree_inj (hs _ hj') (index_degree p hi).1 (e.symm.trans (index_degree p hi).2.symm))
    rw [ite_eq_left he, coeff_C_mul, (ha _ hj').below hl, mul_zero]
  rw [ite_eq_right he, map_zero]

omit [Fact p.Prime] in
private theorem next_rest (hi : 0 < i) (hj : indexAt p i ∈ s) (hs : ∀ j ∈ s, start p ≤ j) :
    rest p (i + 1) s A u = rest p i s A u - C (u (indexAt p i)) * A (indexAt p i) := by
  rw [eq_sub_iff_add_eq, rest, rest, ← sum_erase_add _ _ hj, ← sum_erase_add s _ hj]
  rw [ite_eq_right (by have := (index_degree p hi).2; omega : ¬ i + 1 ≤ degree p (indexAt p i)),
    add_zero, ite_eq_left (index_degree p hi).2.ge]
  congr 1
  refine sum_congr rfl fun j h ↦ ?_
  obtain ⟨hne, hmem⟩ := mem_erase.mp h
  have hd : degree p j ≠ i := fun e ↦ hne (degree_inj (hs j hmem) (index_degree p hi).1
    (e.trans (index_degree p hi).2.symm))
  simp only [show i + 1 ≤ degree p j ↔ i ≤ degree p j by omega]

/-- Let a finite set of allowed indices contain the pivots in a
contiguous interval of positive degrees ending at or below `depth p`. Suppose the series have
the prescribed pivots over the local ring, the row and the pivot
series have certified digits through the cutoff, and the supplied
coefficient bounds hold. At a prime through eleven, a successful
check gives the required bounds throughout that interval. -/
public theorem check_sound [Fact (p ≤ 11)] {l : ℕ} {B : ℕ → ℕ}
    (hs : ∀ j ∈ s, start p ≤ j) (ha : ∀ j ∈ s, Pivot (integral p) (degree p j) (A j))
    (hu : ∀ j ∈ s, Multiple p (supplied p e m j) (u j))
    (hi : 0 < i) (hl : i + l ≤ depth p + 1)
    (hb : ∀ k, i ≤ k → k < i + l → indexAt p k ∈ s ∧
      Jet p (depth p + 1) (B (indexAt p k)) (A (indexAt p k)))
    (hx : Jet p (depth p + 1) x (rest p i s A u)) (hc : check p e m B l i x = true) :
    ∀ k, i ≤ k → k < i + l → Multiple p (needed p e m (indexAt p k)) (u (indexAt p k)) := by
  induction l generalizing i x with
  | zero => intro k h₁ h₂; omega
  | succ l ih =>
    obtain ⟨hj, hq⟩ := hb i le_rfl (by omega)
    have hd := (hx i (by omega)).2
    rw [rest_coeff hi hj hs ha] at hd
    rw [check, Bool.and_eq_true] at hc
    intro k hk hk'
    rcases hk.eq_or_lt with rfl | hk
    · exact cell_bound hc.1 hd (hu _ hj)
    · apply ih (i := i + 1) (x := remove p (depth p + 1) x (digit x i) (B (indexAt p i)))
        (by omega) (by omega) (fun k h₁ h₂ ↦ hb k (by omega) (by omega)) _ hc.2 k hk (by omega)
      rw [next_rest hi hj hs]
      exact hx.remove hq hd

end MathlibExt.PartitionCongruences.Packed

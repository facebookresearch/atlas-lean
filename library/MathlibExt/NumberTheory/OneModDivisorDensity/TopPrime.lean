/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.OneModDivisorDensity.CoverageAverage
public import MathlibExt.NumberTheory.OneModDivisorDensity.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Tactic.Linarith

/-!
# Covering a residue with a larger prime

A prime above the small-prime cutoff does not change the small divisibility pattern when
removed. If its inverse class is covered, the prime times a covering subset product is a witness.
-/

namespace MathlibExt.NumberTheory.OneModDivisorDensity

open Finset Real OneModDivisorDensityErdosProblem697Wanted

/-- **Removing a top prime.** Let $S$ consist of the primes up to $Y\ge m>1$ coprime to $m$.
Suppose a prime $Y<q\le Z$ divides $n$ and that $k$ primes of $S$ divide $n$, with $k\le v$
and $ZY^v<\exp(m^\alpha)$. If $n$ has no admissible divisor, then, for any $H\le2^k$,
the inverse class of $q$ occurs among the missing residues above budget $H$ at $n/q$. -/
public theorem exists_missing_of_top {m n q : ℕ} (hm : 2 ≤ m) {Y Z v H α : ℝ} (hY : (m : ℝ) ≤ Y)
    (hq : q.Prime) (hlo : Y < q) (hhi : (q : ℝ) ≤ Z) (hd : q ∣ n)
    (hv : (((reducedPrimes m Y).filter (· ∣ n)).card : ℝ) ≤ v)
    (hH : H ≤ (2 : ℝ) ^ ((reducedPrimes m Y).filter (· ∣ n)).card)
    (hsize : Z * Y ^ v < exp ((m : ℝ) ^ α)) (hn : n ∉ oneModDivisible m α) :
    ∃ a ∈ missingAbove m (reducedPrimes m Y) H (n / q), a * q ≡ 1 [MOD m] := by
  let s := reducedPrimes m Y
  let r := n / q
  have hqr : q * r = n := Nat.mul_div_cancel' hd
  have hmq : m < q := by exact_mod_cast hY.trans_lt hlo
  have hcop := hq.coprime_iff_not_dvd.mpr (fun h ↦ hmq.not_ge (Nat.le_of_dvd (by omega) h))
  obtain ⟨a, ham, ha⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop (by omega)
  have haq : a * q ≡ 1 [MOD m] := by
    simpa only [Nat.ModEq, mul_comm a q, Nat.mod_eq_of_lt (by omega : 1 < m)] using ha
  have hsel : s.filter (· ∣ n) = s.filter (· ∣ r) := by
    ext p
    simp only [mem_filter]
    by_cases hp : p ∈ s
    · have hpr := Nat.prime_of_mem_primesLE (mem_filter.mp hp).1
      have hpY := (Nat.mem_primesLE.mp (mem_filter.mp hp).1).1
      have hpq : p < q := hpY.trans_lt ((Nat.floor_lt (by linarith : 0 ≤ Y)).mpr hlo)
      rw [← hqr, (Nat.coprime_primes hpr hq |>.mpr hpq.ne).dvd_mul_left]
    · simp [hp]
  change H ≤ (2 : ℝ) ^ (s.filter (· ∣ n)).card at hH
  change ((s.filter (· ∣ n)).card : ℝ) ≤ v at hv
  rw [hsel] at hH hv
  refine ⟨a, ?_, haq⟩
  change a ∈ (if H ≤ (2 : ℝ) ^ (s.filter (· ∣ r)).card then uncoveredResidues m (s.filter
    (· ∣ r)) else ∅)
  simp only [hH, ite_true]
  apply mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ham,
    (Nat.coprime_of_mul_modEq_one q haq).symm⟩, ?_⟩
  rintro hmem
  obtain ⟨w, hw, hwa⟩ := mem_image.mp hmem
  have hw' := mem_powerset.mp hw
  have hprops (p : ℕ) (hp : p ∈ w) : p.Prime ∧ p ∣ r :=
    ⟨Nat.prime_of_mem_primesLE (mem_filter.mp (mem_filter.mp (hw' hp)).1).1,
      (mem_filter.mp (hw' hp)).2⟩
  let d := ∏ p ∈ w, p
  have hda : d ≡ a [MOD m] := (Nat.mod_modEq d m).symm.trans (hwa ▸ Nat.ModEq.rfl)
  have hd0 : 0 < d := prod_pos (fun p hp ↦ (hprops p hp).1.pos)
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hY1 : 1 ≤ Y := by linarith
  have hZ : 0 ≤ Z := (Nat.cast_nonneg q).trans hhi
  have hdY : (d : ℝ) ≤ Y ^ v := calc
    _ = ∏ p ∈ w, (p : ℝ) := Nat.cast_prod ..
    _ ≤ ∏ _ ∈ w, Y := prod_le_prod₀ (fun p _ ↦ Nat.cast_nonneg p) fun p hp ↦
      (Nat.cast_le.mpr (Nat.mem_primesLE.mp (mem_filter.mp (mem_filter.mp (hw' hp)).1).1).1).trans
        (Nat.floor_le (by linarith))
    _ = Y ^ (w.card : ℝ) := by simp
    _ ≤ _ := rpow_le_rpow_of_exponent_le hY1 ((Nat.cast_le.mpr (card_le_card hw')).trans hv)
  apply hn
  refine ⟨d * q, (hda.mul_right q).trans haq, ?_, ?_, ?_⟩
  · exact hq.one_lt.trans_le (Nat.le_mul_of_pos_left _ hd0)
  · rw [Nat.cast_mul, mul_comm]
    exact (mul_le_mul hhi hdY (Nat.cast_nonneg _) (by positivity)).trans_lt hsize
  · rw [← hqr, mul_comm d]
    exact Nat.mul_dvd_mul_left q (Finset.prod_primes_dvd r
      (fun p hp ↦ (hprops p hp).1.prime) (fun p hp ↦ (hprops p hp).2))

end MathlibExt.NumberTheory.OneModDivisorDensity

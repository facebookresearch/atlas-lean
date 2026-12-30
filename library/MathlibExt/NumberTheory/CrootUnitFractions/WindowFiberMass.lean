/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.CrootUnitFractions.SquarefreeFamily
import Mathlib.Analysis.SpecialFunctions.Log.InvLog
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Retaining a large prime fiber in a short window

Missing at most `B^111` denominators costs at most `B^(-29)` in reciprocal mass. This is
smaller than a fixed fraction of the regularity threshold for every prime up to `B^28`.
-/

open Filter Finset Real Topology

namespace MathlibExt.NumberTheory.CrootUnitFractions

/-- The union of the prime factors of the denominators in `E`. -/
@[expose] public def familyPrimes (E : Finset ℕ) : Finset ℕ := E.biUnion Nat.primeFactors

/-- Every prime `q` occurring in `E` has reciprocal mass at least `1/(100 q log log B)`
on the subfamily of multiples of `q`. -/
@[expose] public def HasRegularFibers (B : ℕ) (E : Finset ℕ) : Prop :=
  ∀ q ∈ familyPrimes E, 1 / (100 * (q : ℝ) * log (log B)) ≤ ∑ n ∈ E with q ∣ n, (n : ℝ)⁻¹

/-- Members of `E` that divide no integer in `W`. -/
@[expose] public def missed (E : Finset ℕ) (W : Finset ℤ) : Finset ℕ :=
  E.filter (fun n : ℕ ↦ ¬∃ w ∈ W, (n : ℤ) ∣ w)

/-- For admissible families at scale `B`, every occurring prime is prime and at most `B^28`. -/
public theorem familyPrimes_subset {B : ℕ} {E : Finset ℕ}
    (hE : ∀ n ∈ E, AdmissibleDenominator B n) : familyPrimes E ⊆ (B ^ 28).primesLE := by
  intro p hp
  obtain ⟨n, hn, hpn⟩ := mem_biUnion.mp hp
  exact Nat.mem_primesLE.mpr ⟨(hE n hn).2.2.2.1 p hpn, Nat.prime_of_mem_primeFactors hpn⟩

private theorem missed_mass_le {B : ℕ} {E : Finset ℕ} {W : Finset ℤ} (hB : 0 < B)
    (hE : ∀ n ∈ E, AdmissibleDenominator B n) (hm : (missed E W).card ≤ B ^ 111) :
    (∑ n ∈ missed E W, (n : ℝ)⁻¹) ≤ ((B : ℝ) ^ 29)⁻¹ := by
  have hb : 0 < (B : ℝ) := Nat.cast_pos.mpr hB
  have h := (missed E W).sum_le_card_nsmul (fun n ↦ (n : ℝ)⁻¹) ((B : ℝ) ^ 140)⁻¹
    fun n hn ↦ inv_anti₀ (pow_pos hb _) (by exact_mod_cast (hE n (mem_filter.mp hn).1).2.1)
  rw [nsmul_eq_mul] at h
  have hc : ((missed E W).card : ℝ) ≤ (B : ℝ) ^ 111 := by exact_mod_cast hm
  refine (h.trans (mul_le_mul_of_nonneg_right hc (by positivity))).trans_eq ?_
  rw [show (B : ℝ) ^ 140 = (B : ℝ) ^ 111 * (B : ℝ) ^ 29 by rw [← pow_add], mul_inv,
    ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hb.ne'), one_mul]

/-- Under regularity, if at most `B^111` admissible denominators miss `W` and
`0 < 400 * log log B ≤ B`, the `q`-fiber that meets the window has mass above
`1/(200 q log log B)` for every prime of the family. -/
public theorem retained_fiber_mass_gt {B q : ℕ} {E : Finset ℕ} {W : Finset ℤ}
    (hB : 0 < B) (hL : 0 < log (log B)) (hscale : 400 * log (log B) ≤ B)
    (hE : ∀ n ∈ E, AdmissibleDenominator B n) (hreg : HasRegularFibers B E)
    (hm : (missed E W).card ≤ B ^ 111) (hq : q ∈ familyPrimes E) :
    1 / (200 * (q : ℝ) * log (log B)) <
      ∑ n ∈ (E.filter (q ∣ ·)).filter (fun n : ℕ ↦ ∃ w ∈ W, (n : ℤ) ∣ w), (n : ℝ)⁻¹ := by
  let T := E.filter (q ∣ ·)
  obtain ⟨hqB, hpr⟩ := Nat.mem_primesLE.mp (familyPrimes_subset hE hq)
  have hb : 0 < (B : ℝ) := Nat.cast_pos.mpr hB
  have hq₀ : 0 < (q : ℝ) := Nat.cast_pos.mpr hpr.pos
  have hqB' : (q : ℝ) ≤ (B : ℝ) ^ 28 := by exact_mod_cast hqB
  have hden : 400 * (q : ℝ) * log (log B) ≤ (B : ℝ) ^ 29 := by
    calc
      _ = (400 * log (log B)) * q := by ring
      _ ≤ (B : ℝ) * (B : ℝ) ^ 28 := mul_le_mul hscale hqB' hq₀.le hb.le
      _ = _ := (pow_succ' (B : ℝ) 28).symm
  have hloss : (∑ n ∈ missed T W, (n : ℝ)⁻¹) ≤ 1 / (400 * (q : ℝ) * log (log B)) := by
    rw [one_div]
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (filter_subset _ _))
      (fun n _ _ ↦ by positivity)).trans
      ((missed_mass_le hB hE hm).trans (inv_anti₀ (by positivity) hden))
  have hgap : 1 / (200 * (q : ℝ) * log (log B)) + 1 / (400 * (q : ℝ) * log (log B)) <
      1 / (100 * (q : ℝ) * log (log B)) := by field_simp; norm_num
  have hsplit := T.sum_filter_add_sum_filter_not (fun n : ℕ ↦ ∃ w ∈ W, (n : ℤ) ∣ w)
    (fun n ↦ (n : ℝ)⁻¹)
  change (∑ n ∈ T.filter (fun n : ℕ ↦ ∃ w ∈ W, (n : ℤ) ∣ w), (n : ℝ)⁻¹) +
    (∑ n ∈ missed T W, (n : ℝ)⁻¹) = ∑ n ∈ T, (n : ℝ)⁻¹ at hsplit
  have hfull : 1 / (100 * (q : ℝ) * log (log B)) ≤ ∑ n ∈ T, (n : ℝ)⁻¹ := hreg q hq
  change _ < ∑ n ∈ T.filter (fun n : ℕ ↦ ∃ w ∈ W, (n : ℤ) ∣ w), (n : ℝ)⁻¹
  linarith

end MathlibExt.NumberTheory.CrootUnitFractions

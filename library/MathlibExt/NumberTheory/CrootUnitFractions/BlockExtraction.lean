/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.CrootUnitFractions.WindowDichotomy
public import MathlibExt.NumberTheory.CrootUnitFractions.RegularFamily

/-!
# One extraction step for the interval property

A regular family near mass two either has the required common multiple in every relevant
window, or one member of a split pair carries enough mass to extract a regular block just
below two thirds. All prime factors of that block divide the selected window integer.
-/

open Filter Finset Real Topology

namespace MathlibExt.NumberTheory.CrootUnitFractions

/-- A family with mass in `[2 - 3/B^140, 2)` that has a common multiple in every integer
window of diameter at most `B^105` missed by at most `B^111` of its members. -/
@[expose] public def IsIntervalCore (B : ℕ) (D : Finset ℕ) : Prop :=
  (2 - 3 * ((B : ℝ) ^ 140)⁻¹ ≤ ∑ n ∈ D, (n : ℝ)⁻¹) ∧ (∑ n ∈ D, (n : ℝ)⁻¹) < 2 ∧
    ∀ W : Finset ℤ, (missed D W).card ≤ B ^ 111 →
      (∀ x ∈ W, ∀ y ∈ W, (x - y).natAbs ≤ B ^ 105) → HasCommonMultiple D W

/-- A regular family of mass in `[2/3 - 1/B^140, 2/3)` whose prime support has reciprocal
mass below `0.64 * log log B`. -/
@[expose] public def IsSmallBlock (B : ℕ) (D : Finset ℕ) : Prop :=
  HasRegularFibers B D ∧ (2 / 3 - ((B : ℝ) ^ 140)⁻¹ ≤ ∑ n ∈ D, (n : ℝ)⁻¹) ∧
    (∑ n ∈ D, (n : ℝ)⁻¹) < 2 / 3 ∧ (∑ p ∈ familyPrimes D, (p : ℝ)⁻¹) < 0.64 * log (log B)

private theorem exceptional_mass_bound {B : ℕ} {E R : Finset ℕ} (hB : 2 ≤ B)
    (hR : R ⊆ E) (hE : ∀ n ∈ E, AdmissibleDenominator B n) (hc : R.card ≤ 2 * B ^ 111) :
    ρ[R] ≤ 1 / 4 := by
  have hb : 0 < (B : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs := R.sum_le_card_nsmul (fun n ↦ (n : ℝ)⁻¹) ((B : ℝ) ^ 140)⁻¹
    fun n hn ↦ inv_anti₀ (pow_pos hb _) (by exact_mod_cast (hE n (hR hn)).2.1)
  rw [nsmul_eq_mul, ← div_eq_mul_inv] at hs
  apply hs.trans ((div_le_div_iff₀ (pow_pos hb _) (by norm_num)).mpr ?_)
  have h8 : (8 : ℝ) ≤ (B : ℝ) ^ 29 := by
    exact_mod_cast (show 8 ≤ B ^ 29 from
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 3 ≤ 29)).trans
        (Nat.pow_le_pow_left hB 29))
  have hc' : (R.card : ℝ) ≤ 2 * (B : ℝ) ^ 111 := by exact_mod_cast hc
  rw [one_mul, show (B : ℝ) ^ 140 = (B : ℝ) ^ 111 * B ^ 29 by rw [← pow_add]]
  nlinarith [mul_le_mul_of_nonneg_left h8 (pow_nonneg hb.le 111)]

private theorem mass_le_two_fibers_add_exceptions (E : Finset ℕ) (a b : ℤ) :
    ρ[E] ≤ ρ[E.filter (fun n : ℕ ↦ (n : ℤ) ∣ a)] + ρ[E.filter (fun n : ℕ ↦ (n : ℤ) ∣ b)] +
      ρ[E.filter (fun n : ℕ ↦ ¬((n : ℤ) ∣ a ∨ (n : ℤ) ∣ b))] := by
  simp only [sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun n _ ↦ ?_
  by_cases ha : (n : ℤ) ∣ a <;> by_cases hb : (n : ℤ) ∣ b <;> simp [ha, hb]

private theorem support_subset_at {D E : Finset ℕ} {w : ℤ} (hDE : D ⊆ E)
    (hdiv : ∀ n ∈ D, (n : ℤ) ∣ w) : familyPrimes D ⊆ primeSupportAt (familyPrimes E) w := by
  intro p hp
  obtain ⟨n, hn, hpn⟩ := mem_biUnion.mp hp
  exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨n, hDE hn, hpn⟩,
    (Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mem_primeFactors hpn)).trans (hdiv n hn)⟩

/-- At sufficiently large `B`, an admissible family of mass at least `8/3` either contains
an interval core, or contains a small regular block of mass just below `2/3`. -/
public theorem eventually_extract_core_or_block : ∀ᶠ B : ℕ in atTop, ∀ S : Finset ℕ,
    (∀ n ∈ S, AdmissibleDenominator B n) → 8 / 3 ≤ (∑ n ∈ S, (n : ℝ)⁻¹) →
      (∃ D ⊆ S, IsIntervalCore B D) ∨ (∃ T ⊆ S, IsSmallBlock B T) := by
  classical
  filter_upwards [eventually_exists_regular_admissible_subfamily, eventually_window_dichotomy,
    eventually_ge_atTop 16] with B htrim hdich hB
  intro S hS hm
  obtain ⟨E, hES, hreg, hlo, hup⟩ := htrim S 2 hS (by norm_num) (by linarith)
  have hE n (hn : n ∈ E) := hS n (hES hn)
  have heta : ((B : ℝ) ^ 140)⁻¹ ≤ 1 / 16 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by
      exact_mod_cast hB.trans (Nat.le_self_pow (by decide : 140 ≠ 0) B))
  have hEpos : 0 < ρ[E] := by linarith
  have hne : E.Nonempty := by
    by_contra! he
    simp only [he, sum_empty, lt_self_iff_false] at hEpos
  by_cases h : ∀ W : Finset ℤ, (missed E W).card ≤ B ^ 111 →
      (∀ x ∈ W, ∀ y ∈ W, (x - y).natAbs ≤ B ^ 105) → HasCommonMultiple E W
  · left
    exact ⟨E, hES, by linarith [inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg (α := ℝ) B) 140)],
      hup, h⟩
  right
  push Not at h
  obtain ⟨W, hmiss, hdiam, hfail⟩ := h
  obtain ⟨a, ha, b, hb, _, _, hcount, hmass⟩ :=
    (hdich E W hne hE hreg hmiss hdiam).resolve_left hfail
  let F (w : ℤ) := E.filter (fun n : ℕ ↦ (n : ℤ) ∣ w)
  have hex := exceptional_mass_bound (by omega : 2 ≤ B) (filter_subset _ _) hE hcount
  have hcov := mass_le_two_fibers_add_exceptions E a b
  obtain ⟨w, hw, hweight⟩ : ∃ w ∈ ({a, b} : Finset ℤ), 4 / 5 ≤ ρ[F w] := by
    by_cases hwa : 4 / 5 ≤ ρ[F a]
    · exact ⟨a, mem_insert_self .., hwa⟩
    · refine ⟨b, mem_insert_of_mem (mem_singleton_self _), ?_⟩
      change ρ[E] ≤ ρ[F a] + ρ[F b] + _ at hcov
      change 2 - _ ≤ ρ[E] at hlo
      linarith
  have hFE : F w ⊆ E := filter_subset _ _
  obtain ⟨T, hTF, hr, hmin, hmax⟩ := htrim (F w) (2/3) (fun n hn ↦ hE n (hFE hn))
    (by norm_num) (by change _ ≤ ρ[F w]; linarith)
  have hTE := hTF.trans hFE
  have hs := support_subset_at hTE (fun n hn ↦ (mem_filter.mp (hTF hn)).2)
  exact ⟨T, hTE.trans hES, hr, hmin, hmax,
    (sum_le_sum_of_subset_of_nonneg hs (fun p _ _ ↦ by positivity)).trans_lt (hmass w hw).2⟩

end MathlibExt.NumberTheory.CrootUnitFractions

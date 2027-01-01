/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Haplotyping.MECFailure

/-!
# Bi-substitution rates and minimum error correction

A strict majority of errors at one site gives a better candidate under a per-read distance
condition. The probability that all rates stay at or below one half is a product of binomial
lower tails under independent errors.
-/

public section

namespace Cslib.Bioinformatics.Haplotyping.ReadData

open Finset
open scoped unitInterval

/-- Let `h` be the true haplotype and `s` the true read origins. Boolean complementation
reverses an allele's sign, and `none` marks an unobserved site. Each read covers at least two
sites, as in the fragment model, although neither conclusion needs this lower bound.

If each read has no more mismatches with its true copy than with the opposite copy, then at
any site with error rate above one half, flipping just that allele gives a distinct haplotype
with strictly smaller minimum error correction score. This is the version with the additional
read distance hypothesis, derived here.

Independently of that hypothesis, when each observed allele flips independently with probability
`p`, the probability that no site exceeds one half is the product of the binomial lower tails
through half the coverage, rounded down. An uncovered site has rate zero and contributes one.

Source: [S. Majidian, M. H. Kahaei and D. de Ridder, *Minimum error correction-based haplotype
assembly: Considerations for long read data* (Theorems 1 and 2)][majidian2020mec]
(not read; unverified) -/
theorem biSubstitutionRate_mecFailure {n m : ℕ} (D : ReadData n m)
    (_hcover : ∀ i, 2 ≤ (D.covered i).card) (h : Fin m → Bool) (s : Fin n → Bool) (p : I) :
    ((∀ i, D.rowFlips h i (s i) ≤ D.rowFlips h i (!s i)) →
      ∀ k, 1 / 2 < (D.siteErrors h s k : ℝ) / (D.observedReads k).card →
        ∃ g, g = Function.update h k (!h k) ∧ g ≠ h ∧ D.profiledMEC g < D.profiledMEC h) ∧
    (D.errorLaw p).real {e | ∀ j, ((D.withErrors h s e).siteErrors h s j : ℝ) /
        (D.observedReads j).card ≤ 1 / 2} =
      ∏ j, ∑ a ∈ range ((D.observedReads j).card / 2 + 1),
        ((D.observedReads j).card.choose a : ℝ) * (p : ℝ) ^ a *
          (1 - p : ℝ) ^ ((D.observedReads j).card - a) := by
  have rate_le (a c : ℕ) (hac : a ≤ c) : (a : ℝ) / c ≤ 1 / 2 ↔ 2 * a ≤ c := by
    rcases Nat.eq_zero_or_pos c with rfl | hc
    · have : a = 0 := Nat.eq_zero_of_le_zero hac
      simp [this]
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hc) zero_lt_two, one_mul, mul_comm]
    exact_mod_cast Iff.rfl
  constructor
  · intro hclose k hrate
    have hrow (i : Fin n) : 2 * D.rowFlips h i (s i) ≤ (D.covered i).card := by
      rw [← D.rowFlips_add_not h i (s i), two_mul]
      exact Nat.add_le_add_left (hclose i) _
    have hsite := lt_of_not_ge (fun hle => hrate.not_ge
      ((rate_le (D.siteErrors h s k) (D.observedReads k).card (card_filter_le _ _)).2 hle))
    have hlt := D.profiledMEC_update_lt h s k hrow hsite
    exact ⟨_, rfl, ne_of_apply_ne D.profiledMEC hlt.ne, hlt⟩
  · rw [← D.prob_no_site_majority h s p]
    congr 1
    ext e
    simp only [Set.mem_ofPred_eq, siteErrors_withErrors]
    exact forall_congr' fun j => rate_le _ _ (by
      simpa [Nat.card_eq_fintype_card] using (e j).ncard_le_card)

end Cslib.Bioinformatics.Haplotyping.ReadData

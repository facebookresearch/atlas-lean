/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ArithmeticFunction.OddPerfectSupport.Caps
import Mathlib.Tactic.Linarith

/-!
# Separating an exceptionally large Euler prime

The abundance product limits the numbers of prime divisors congruent to
one modulo five and twenty-five. The valuation bound first forces the
Euler prime past 1000 if the exponent of five is at least forty. Repeating
the abundance estimate without that prime sharpens both counts.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.OddPerfectSupport

/-- Lower bound for the Euler prime in the large-exponent case. -/
def cutoff : ℕ := 5 ^ 22 - 1

namespace Candidate

variable {N E m skip : ℕ} {xs ys : List ℕ} (h : Candidate N E)
include h

private theorem full_cap (hx : gaps m 0 5 xs = true) (hy : gaps 1 skip 5 ys = true)
    (ht : 10 ≤ xs.length + ys.length) (hp : 1 ≤ xs.length)
    (hk : m ∣ skip - 1) (hb : ceilingProd ys * ceilingProd xs < 2) :
    (residue N m).card < xs.length := by
  by_contra! hr
  have hu := h.split_bound (Finset.Subset.refl _) (h.card.trans ht) hx hy hp (fun _ => hk) hr
  rw [prod_abundance h.perfect] at hu
  exact hb.not_ge hu

private theorem reduced_cap (he : 1001 ≤ E) (hd : 5 ∣ E + 1) (hm : 5 ∣ m)
    (hx : gaps m 0 5 xs = true) (hy : gaps 1 skip 5 ys = true)
    (ht : 9 ≤ xs.length + ys.length) (hp : 1 ≤ xs.length)
    (hk : m ∣ skip - 1)
    (hb : ceilingProd ys * ceilingProd xs * ceilingRatio 1001 < 2) :
    (residue N m).card < xs.length := by
  by_contra! hr
  let S := N.primeFactors.erase E
  have hs : S.card ≤ xs.length + ys.length := by
    rw [show S = N.primeFactors.erase E by rfl, Finset.card_erase_of_mem h.mem]
    have := h.card
    omega
  have ht' : residue N m ⊆ S.filter fun p => m ∣ p - 1 := by
    intro p hq
    obtain ⟨hp, hg⟩ := Finset.mem_filter.mp hq
    refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨?_, hp⟩, hg⟩
    have := hm.trans hg
    omega
  have hu := h.split_bound (Finset.erase_subset _ _) hs hx hy hp (fun _ => hk)
    (hr.trans (Finset.card_le_card ht'))
  have hv : 0 ≤ ∏ p ∈ S, abundance N p := Finset.prod_nonneg fun p hq =>
    zero_le_one.trans (one_le_abundance N
      (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq)).two_le)
  apply hb.not_ge
  rw [← prod_abundance h.perfect, ← Finset.prod_erase_mul _ _ h.mem]
  exact mul_le_mul hu (ratio_bound N (by decide) he)
    (zero_le_one.trans (one_le_abundance N (by omega))) (hv.trans hu)

/-- If the exponent of five is at least forty, the Euler prime of a
candidate is at least `5 ^ 22 - 1`. -/
theorem large_euler (h₅ : 40 ≤ N.factorization 5) : cutoff ≤ E := by
  have hn : (residue N 5).card < 7 := by
    exact h.full_cap (xs := [11, 31, 41, 61, 71, 101, 131]) (ys := [5, 7, 13])
      (skip := 11) (by decide +kernel) (by decide +kernel) le_rfl (by decide)
      (by decide) (by decide +kernel)
  have hm : (residue N 25).card < 4 := by
    exact h.full_cap (xs := [101, 151, 251, 401]) (ys := [5, 7, 11, 13, 17, 19])
      (skip := 1) (by decide +kernel) (by decide +kernel) le_rfl (by decide)
      (by decide) (by decide +kernel)
  have hv := h.five_bound
  have hl : 12 ≤ (E + 1).factorization 5 := by
    have := Nat.mul_le_mul (show (residue N 5).card + 1 ≤ 7 by omega)
      (show (residue N 25).card + 1 ≤ 4 by omega)
    omega
  have hdiv := Nat.prime_five.pow_dvd_iff_le_factorization (show E + 1 ≠ 0 by omega) |>.mpr hl
  have hd : 5 ∣ E + 1 := (show 5 ∣ 5 ^ 12 by decide).trans hdiv
  have he : 1001 ≤ E := by
    have hu : 244140625 ≤ E + 1 := Nat.le_of_dvd (by omega) hdiv
    omega
  have hn' : (residue N 5).card < 6 := by
    exact h.reduced_cap he hd (m := 5) dvd_rfl
      (xs := [11, 31, 41, 61, 71, 101]) (ys := [5, 7, 13]) (skip := 11)
      (by decide +kernel) (by decide +kernel) le_rfl (by decide) (by decide) (by decide +kernel)
  have hm' : (residue N 25).card < 3 := by
    exact h.reduced_cap he hd (m := 25) (by decide)
      (xs := [101, 151, 251]) (ys := [5, 7, 11, 13, 17, 19]) (skip := 1)
      (by decide +kernel) (by decide +kernel) le_rfl (by decide) (by decide) (by decide +kernel)
  have hl' : 22 ≤ (E + 1).factorization 5 := by
    have := Nat.mul_le_mul (show (residue N 5).card + 1 ≤ 6 by omega)
      (show (residue N 25).card + 1 ≤ 3 by omega)
    omega
  have hd' := (Nat.prime_five.pow_dvd_iff_le_factorization (show E + 1 ≠ 0 by omega)).mpr hl'
  exact Nat.sub_le_iff_le_add.mpr (Nat.le_of_dvd (by omega) hd')

end Candidate

end MetaMathlibExt.OddPerfectSupport

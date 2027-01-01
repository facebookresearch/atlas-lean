/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ArithmeticFunction.OddPerfectSupport.SupportBound
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Bounding abundance by a list of prime thresholds

Check the gaps in a proposed list of lower bounds on successive
permitted primes. The ratio at each threshold bounds the corresponding
factor from above. A shorter support can only decrease this product.
For residue constraints, select the required number from that class
before estimating the contribution of the remaining primes.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.OddPerfectSupport

/-- Test coprimality to the factorial of the predecessor. Only the forward
implication from primality is needed. -/
def smallPrime (p : ℕ) := Nat.gcd p (Nat.factorial (p - 1)) == 1

/-- A prime passes the test by `Nat.Prime.coprime_factorial_of_lt`. -/
theorem smallPrime_of_prime {p : ℕ} (hp : p.Prime) : smallPrime p = true := by
  have := hp.pos
  exact beq_iff_eq.mpr (hp.coprime_factorial_of_lt (by omega)).gcd_eq_one

/-- Check lower thresholds from `lo` on, excluding `skip` and requiring
`m` to divide each permitted prime's predecessor. -/
def gaps (m skip : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | lo, x :: xs =>
    2 ≤ x && ((List.range' lo (x - lo)).all fun p =>
      !(p != skip && m ∣ p - 1 && smallPrime p)) && gaps m skip (x + 1) xs

/-- The infinite geometric bound at a base `p > 1`. -/
def ceilingRatio (p : ℕ) : ℚ := (p : ℚ) / (↑(p - 1 : ℕ) : ℚ)

/-- Product of infinite geometric bounds along the threshold list. -/
def ceilingProd (xs : List ℕ) : ℚ := (xs.map ceilingRatio).prod

variable {N E m skip lo x p : ℕ} {xs : List ℕ} {S : Finset ℕ}

/-- The ratio at a base at least as large as a threshold of at least two
is bounded by the infinite ratio at that threshold. -/
theorem ratio_bound (N : ℕ) (hx : 2 ≤ x) (hp : x ≤ p) :
    abundance N p ≤ ceilingRatio x := by
  have ht : 2 ≤ p := by omega
  apply le_trans (b := ceilingRatio p)
  · exact (le_div_iff₀ (by exact_mod_cast (show 0 < p - 1 by omega))).mpr
      (abundance_upper N ht)
  apply (div_le_div_iff₀ (by exact_mod_cast (show 0 < p - 1 by omega))
    (by exact_mod_cast (show 0 < x - 1 by omega))).mpr
  exact_mod_cast (show p * (x - 1) ≤ x * (p - 1) by
    rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_one, Nat.mul_one, Nat.mul_comm]
    omega)

private theorem ceiling_ge (hg : gaps m skip lo xs = true) : 1 ≤ ceilingProd xs := by
  induction xs generalizing lo with
  | nil => simp [ceilingProd]
  | cons x xs ih =>
    simp only [gaps, Bool.and_eq_true, decide_eq_true_eq] at hg
    have hh : 1 ≤ ceilingRatio x := (one_le_div
      (by exact_mod_cast (show 0 < x - 1 by omega))).mpr (by exact_mod_cast Nat.sub_le x 1)
    simpa [ceilingProd] using one_le_mul_of_one_le_of_one_le hh (ih hg.2)

/-- For primes at least `lo`, distinct from `skip` and one modulo `m`,
the product of their ratios is bounded by `ceilingProd xs` if the gaps
are checked and the set has at most `xs.length` elements. -/
theorem bounded_by_list (N : ℕ) (hg : gaps m skip lo xs = true) (hc : S.card ≤ xs.length)
    (hs : ∀ p ∈ S, p.Prime ∧ lo ≤ p ∧ p ≠ skip ∧ m ∣ p - 1) :
    ∏ p ∈ S, abundance N p ≤ ceilingProd xs := by
  induction xs generalizing lo S with
  | nil =>
    have he : S = ∅ := Finset.card_eq_zero.mp (by simpa using hc)
    simp [he, ceilingProd]
  | cons x xs ih =>
    rcases S.eq_empty_or_nonempty with rfl | hn
    · rw [Finset.prod_empty]
      exact ceiling_ge hg
    simp only [gaps, Bool.and_eq_true, decide_eq_true_eq] at hg
    let t := S.min' hn
    have ht : t ∈ S := S.min'_mem hn
    obtain ⟨hp, hl, he, hd⟩ := hs t ht
    have hx : x ≤ t := by
      by_contra! hlt
      have hm := List.mem_range'_1.mpr (show lo ≤ t ∧ t < lo + (x - lo) by omega)
      have := List.all_eq_true.mp hg.1.2 t hm
      simp [he, hd, smallPrime_of_prime hp] at this
    have hi : ∏ p ∈ S.erase t, abundance N p ≤ ceilingProd xs := by
      apply ih hg.2
      · rw [Finset.card_erase_of_mem ht]
        simp only [List.length_cons] at hc
        omega
      intro p h
      obtain ⟨hne, hs'⟩ := Finset.mem_erase.mp h
      obtain ⟨hp, _, he, hd⟩ := hs p hs'
      exact ⟨hp, hx.trans_lt (lt_of_le_of_ne (S.min'_le p hs') hne.symm), he, hd⟩
    rw [← Finset.mul_prod_erase _ _ ht]
    have hpos := (zero_le_one.trans (one_le_abundance N hp.two_le)).trans (ratio_bound N hg.1.1 hx)
    exact mul_le_mul (ratio_bound N hg.1.1 hx) hi
      (Finset.prod_nonneg fun p e =>
        zero_le_one.trans (one_le_abundance N (hs p (Finset.mem_of_mem_erase e)).1.two_le)) hpos

/-- Bound the product of ratios on a subset of a candidate's prime divisors
by two checked ceiling products starting at five. Their combined lengths must
cover the set. The nonempty first list requires at least its length in primes
congruent to one modulo `m`, including `skip` if present. The second list can
then exclude `skip`. -/
theorem Candidate.split_bound (h : Candidate N E) {ys : List ℕ}
    (hs : S ⊆ N.primeFactors) (hc : S.card ≤ xs.length + ys.length)
    (hx : gaps m 0 5 xs = true) (hy : gaps 1 skip 5 ys = true)
    (hpos : 1 ≤ xs.length) (hk : skip ∈ S → m ∣ skip - 1)
    (hr : xs.length ≤ (S.filter fun p => m ∣ p - 1).card) :
    ∏ p ∈ S, abundance N p ≤ ceilingProd ys * ceilingProd xs := by
  let T := S.filter fun p => m ∣ p - 1
  let start := S ∩ {skip}
  have ht : start ⊆ T := by
    intro p hp
    obtain ⟨hin, he⟩ := Finset.mem_inter.mp hp
    obtain rfl := Finset.mem_singleton.mp he
    exact Finset.mem_filter.mpr ⟨hin, hk hin⟩
  have hl : start.card ≤ xs.length :=
    (Finset.card_le_card (show start ⊆ {skip} from Finset.inter_subset_right)).trans
      (by simpa using hpos)
  obtain ⟨U, hu, hut, hu'⟩ := Finset.exists_subsuperset_card_eq ht hl hr
  have hus : U ⊆ S := hut.trans (Finset.filter_subset _ _)
  have h₁ : ∏ p ∈ U, abundance N p ≤ ceilingProd xs := by
    apply bounded_by_list N hx hu'.le
    intro p hp
    have hm := hs (hus hp)
    have ht := Nat.prime_of_mem_primeFactors hm
    exact ⟨ht, h.five_le hm, ht.ne_zero, (Finset.mem_filter.mp (hut hp)).2⟩
  have h₂ : ∏ p ∈ S \ U, abundance N p ≤ ceilingProd ys := by
    apply bounded_by_list N hy
    · rw [Finset.card_sdiff_of_subset hus]
      omega
    intro p hp
    obtain ⟨hp, he⟩ := Finset.mem_sdiff.mp hp
    have hm := hs hp
    refine ⟨Nat.prime_of_mem_primeFactors hm, h.five_le hm, ?_, one_dvd _⟩
    rintro rfl
    exact he (hu (Finset.mem_inter.mpr ⟨hp, Finset.mem_singleton_self _⟩))
  rw [← Finset.prod_sdiff hus]
  exact mul_le_mul h₂ h₁ (Finset.prod_nonneg fun p hp => zero_le_one.trans
    (one_le_abundance N (Nat.prime_of_mem_primeFactors (hs (hus hp))).two_le))
    (zero_le_one.trans (ceiling_ge hy))

/-- Every candidate has both five and seven as prime factors. Omitting either
would force the product of at most ten abundance factors below two. -/
theorem Candidate.small_factors (h : Candidate N E) : 5 ∈ N.primeFactors ∧ 7 ∈ N.primeFactors := by
  have step {t : ℕ} {xs : List ℕ} (hx : gaps 1 t 5 xs = true) (hc : xs.length = 10)
      (hb : ceilingProd xs < 2) : t ∈ N.primeFactors := by
    by_contra hn
    apply hb.not_ge
    rw [← prod_abundance h.perfect]
    apply bounded_by_list N hx (hc ▸ h.card)
    intro p hp
    exact ⟨Nat.prime_of_mem_primeFactors hp, h.five_le hp, by rintro rfl; contradiction, one_dvd _⟩
  constructor
  · exact step (xs := [7, 11, 13, 17, 19, 23, 29, 31, 37, 41])
      (by decide +kernel) rfl (by decide +kernel)
  exact step (xs := [5, 11, 13, 17, 19, 23, 29, 31, 37, 41])
    (by decide +kernel) rfl (by decide +kernel)

end MetaMathlibExt.OddPerfectSupport

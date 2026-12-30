/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.NumberTheory.Amicable
public import Mathlib.NumberTheory.FactorisationProperties
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Amicable pairs and their members

An unordered pair contributes the reciprocal of each of its two members once. Distinct
amicable pairs are disjoint, so this agrees with summing over the union, even before
convergence is known.
-/

@[expose] public section

namespace MathlibExt.NumberTheory

open ArithmeticFunction Finset
open scoped ENNReal

/-- The unordered pairs of distinct positive integers in which the sum of the proper
divisors of each integer is the other integer.

Source: Hanh My Nguyen and Carl Pomerance, *The reciprocal sum of the amicable numbers*,
Mathematics of Computation 88 (2019), 1503–1526, §1 (p. 1503) for the definitions,
§§3.2 and 3.4 (pp. 1511 and 1514) for the ratios and pair weights:
<https://math.dartmouth.edu/~carlp/mcom3362.pdf> (not read; unverified). -/
def amicablePairs : Set (Finset ℕ) :=
  {U | ∃ a b : ℕ, U = {a, b} ∧ 0 < a ∧ 0 < b ∧ a ≠ b ∧
    (∑ d ∈ a.properDivisors, d) = b ∧ (∑ d ∈ b.properDivisors, d) = a}

/-- The members of all amicable pairs, as a set of natural numbers.

Source: Hanh My Nguyen and Carl Pomerance, *The reciprocal sum of the amicable numbers*,
Mathematics of Computation 88 (2019), 1503–1526, §1 (p. 1503) for the definitions,
§§3.2 and 3.4 (pp. 1511 and 1514) for the ratios and pair weights:
<https://math.dartmouth.edu/~carlp/mcom3362.pdf> (not read; unverified). -/
def amicableNumbers : Set ℕ := ⋃ U ∈ amicablePairs, (U : Set ℕ)

/-- The sum of the reciprocals of the members of a finite set. This extends the weight
of an amicable pair to any finite set, with an infinite contribution at zero.

Source: Hanh My Nguyen and Carl Pomerance, *The reciprocal sum of the amicable numbers*,
Mathematics of Computation 88 (2019), 1503–1526, §1 (p. 1503) for the definitions,
§§3.2 and 3.4 (pp. 1511 and 1514) for the ratios and pair weights:
<https://math.dartmouth.edu/~carlp/mcom3362.pdf> (not read; unverified). -/
noncomputable def amicablePairWeight (U : Finset ℕ) : ℝ≥0∞ := ∑ n ∈ U, (n : ℝ≥0∞)⁻¹

/-- For either ordering of two natural numbers, the corresponding set is an amicable
pair exactly when the numbers are positive, distinct and both divisor sums equal their sum.

Source: Hanh My Nguyen and Carl Pomerance, *The reciprocal sum of the amicable numbers*,
Mathematics of Computation 88 (2019), 1503–1526, §1 (p. 1503) for the definitions,
§§3.2 and 3.4 (pp. 1511 and 1514) for the ratios and pair weights:
<https://math.dartmouth.edu/~carlp/mcom3362.pdf> (not read; unverified). -/
theorem mem_amicablePairs_iff {a b : ℕ} :
    {a, b} ∈ amicablePairs ↔ 0 < a ∧ 0 < b ∧ a ≠ b ∧
      sigma 1 a = a + b ∧ sigma 1 b = a + b := by
  rw [sigma_one_apply, sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self,
    Nat.sum_divisors_eq_sum_properDivisors_add_self]
  constructor
  · rintro ⟨x, y, h, hx, hy, hne, hxy, hyx⟩
    have e : ({a, b} : Set ℕ) = {x, y} := by
      simpa using congrArg (fun s : Finset ℕ => (s : Set ℕ)) h
    rcases Set.pair_eq_pair_iff.mp e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  · exact fun h => ⟨a, b, rfl, by omega⟩

private lemma pair_of_mem {U : Finset ℕ} (hU : U ∈ amicablePairs) {n : ℕ} (hn : n ∈ U) :
    U = {n, sigma 1 n - n} := by
  obtain ⟨a, b, rfl, _, _, _, hab, hba⟩ := hU
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl <;>
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self, Nat.add_sub_cancel]
  · rw [hab]
  · rw [hba, Finset.pair_comm]

/-- For any subfamily of amicable pairs, summing the pair weights gives the reciprocal
sum over its union, counting each integer once. No convergence hypothesis is needed.
Derived here.

Source: Hanh My Nguyen and Carl Pomerance, *The reciprocal sum of the amicable numbers*,
Mathematics of Computation 88 (2019), 1503–1526, §1 (p. 1503) for the definitions,
§§3.2 and 3.4 (pp. 1511 and 1514) for the ratios and pair weights:
<https://math.dartmouth.edu/~carlp/mcom3362.pdf> (not read; unverified). -/
theorem tsum_amicablePairWeight {F : Set (Finset ℕ)} (hF : F ⊆ amicablePairs) :
    ∑' U : F, amicablePairWeight U =
      ∑' n : ⋃ U ∈ F, (U : Set ℕ), (n.val : ℝ≥0∞)⁻¹ := by
  have hd : F.PairwiseDisjoint (fun U => (U : Set ℕ)) := by
    intro U hU V hV hne
    exact Set.disjoint_left.mpr fun _ hu hv =>
      hne ((pair_of_mem (hF hU) hu).trans (pair_of_mem (hF hV) hv).symm)
  rw [tsum_biUnion (f := fun n : ℕ => (n : ℝ≥0∞)⁻¹) hd]
  exact tsum_congr fun U => (Finset.tsum_subtype U.val (fun n : ℕ => (n : ℝ≥0∞)⁻¹)).symm

/-- The proper-divisor sum is the full divisor sum minus the number itself. The rational
abundancy index is the full divisor sum divided by the number, with both sides zero at zero.
These identities follow from `ArithmeticFunction.sigma_one_apply`,
`Nat.sum_divisors_eq_sum_properDivisors_add_self`, and the definition of `Nat.abundancyIndex`.

Source: Hanh My Nguyen and Carl Pomerance, *The reciprocal sum of the amicable numbers*,
Mathematics of Computation 88 (2019), 1503–1526, §1 (p. 1503) for the definitions,
§§3.2 and 3.4 (pp. 1511 and 1514) for the ratios and pair weights:
<https://math.dartmouth.edu/~carlp/mcom3362.pdf> (not read; unverified). -/
theorem properDivisors_sum_and_abundancyIndex (n : ℕ) :
    (∑ d ∈ n.properDivisors, d) = sigma 1 n - n ∧
      n.abundancyIndex = (sigma 1 n : ℚ) / n := by
  rw [sigma_one_apply]
  exact ⟨by rw [Nat.sum_divisors_eq_sum_properDivisors_add_self, Nat.add_sub_cancel], rfl⟩

/-- The multiamicable count with both coefficients one counts exactly the amicable pairs
written in increasing order whose smaller member is at most $x$. Derived here.

Source: Hanh My Nguyen and Carl Pomerance, *The reciprocal sum of the amicable numbers*,
Mathematics of Computation 88 (2019), 1503–1526, §1 (p. 1503) for the definitions,
§§3.2 and 3.4 (pp. 1511 and 1514) for the ratios and pair weights:
<https://math.dartmouth.edu/~carlp/mcom3362.pdf> (not read; unverified). -/
theorem multiamicablePairCount_one_one (x : ℕ) :
    AmicableWanted.multiamicablePairCount 1 1 x =
      Nat.card {p : ℕ × ℕ // p.1 ≤ x ∧ p.1 < p.2 ∧ {p.1, p.2} ∈ amicablePairs} := by
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro p
  rw [mem_amicablePairs_iff, one_mul, one_mul]
  omega

/-- Membership in the union of amicable pairs is equivalent to having a partner.

Source: Hanh My Nguyen and Carl Pomerance, *The reciprocal sum of the amicable numbers*,
Mathematics of Computation 88 (2019), 1503–1526, §1 (p. 1503) for the definitions,
§§3.2 and 3.4 (pp. 1511 and 1514) for the ratios and pair weights:
<https://math.dartmouth.edu/~carlp/mcom3362.pdf> (not read; unverified). -/
theorem mem_amicableNumbers_iff {n : ℕ} : n ∈ amicableNumbers ↔ ∃ b, {n, b} ∈ amicablePairs := by
  simp only [amicableNumbers, Set.mem_iUnion, Finset.mem_coe]
  constructor
  · rintro ⟨U, hU, hn⟩
    exact ⟨_, pair_of_mem hU hn ▸ hU⟩
  · rintro ⟨b, hb⟩
    exact ⟨{n, b}, hb, by simp⟩

/-- An amicable number has exactly one partner: its divisor sum minus itself.

Source: Hanh My Nguyen and Carl Pomerance, *The reciprocal sum of the amicable numbers*,
Mathematics of Computation 88 (2019), 1503–1526, §1 (p. 1503) for the definitions,
§§3.2 and 3.4 (pp. 1511 and 1514) for the ratios and pair weights:
<https://math.dartmouth.edu/~carlp/mcom3362.pdf> (not read; unverified). -/
theorem amicable_partner_iff {n b : ℕ} (hn : n ∈ amicableNumbers) :
    {n, b} ∈ amicablePairs ↔ b = sigma 1 n - n := by
  have hs {m : ℕ} (hm : {n, m} ∈ amicablePairs) : m = sigma 1 n - n := by
    rw [(mem_amicablePairs_iff.mp hm).2.2.2.1, Nat.add_sub_cancel_left]
  refine ⟨hs, fun h => ?_⟩
  obtain ⟨m, hm⟩ := mem_amicableNumbers_iff.mp hn
  rwa [h, ← hs hm]

/-- One has proper-divisor sum zero and is not amicable. No perfect number is amicable.

Source: Hanh My Nguyen and Carl Pomerance, *The reciprocal sum of the amicable numbers*,
Mathematics of Computation 88 (2019), 1503–1526, §1 (p. 1503) for the definitions,
§§3.2 and 3.4 (pp. 1511 and 1514) for the ratios and pair weights:
<https://math.dartmouth.edu/~carlp/mcom3362.pdf> (not read; unverified). -/
theorem amicable_exclusions : sigma 1 1 - 1 = 0 ∧ 1 ∉ amicableNumbers ∧
    ∀ n : ℕ, n.Perfect → n ∉ amicableNumbers := by
  have h : sigma 1 1 - 1 = 0 := by simp
  refine ⟨h, fun h₁ => ?_, fun n hn h₂ => ?_⟩
  · exact (Nat.lt_irrefl 0) (mem_amicablePairs_iff.mp ((amicable_partner_iff h₁).mpr h.symm)).2.1
  · have e := hn.1.symm.trans (properDivisors_sum_and_abundancyIndex n).1
    exact (mem_amicablePairs_iff.mp ((amicable_partner_iff h₂).mpr e)).2.2.1 rfl

/-- The weight of an amicable pair is the sum of its two members' reciprocals.
This is a corollary of `Finset.sum_pair`.

Source: Hanh My Nguyen and Carl Pomerance, *The reciprocal sum of the amicable numbers*,
Mathematics of Computation 88 (2019), 1503–1526, §1 (p. 1503) for the definitions,
§§3.2 and 3.4 (pp. 1511 and 1514) for the ratios and pair weights:
<https://math.dartmouth.edu/~carlp/mcom3362.pdf> (not read; unverified). -/
theorem amicablePairWeight_pair {a b : ℕ} (h : {a, b} ∈ amicablePairs) :
    amicablePairWeight {a, b} = (a : ℝ≥0∞)⁻¹ + (b : ℝ≥0∞)⁻¹ := by
  exact Finset.sum_pair (f := fun n : ℕ => (n : ℝ≥0∞)⁻¹) (mem_amicablePairs_iff.mp h).2.2.1

/-- For any family of amicable pairs and any set of individual amicable numbers, the
respective weights are suprema of finite subsums in $[0,\infty]$. The same formulas apply
to all families of finite sets of naturals and all sets of naturals, taking $1/0=\infty$.
Both formulas are instances of `tsum_eq_iSup_sum`.

Source: Hanh My Nguyen and Carl Pomerance, *The reciprocal sum of the amicable numbers*,
Mathematics of Computation 88 (2019), 1503–1526, §1 (p. 1503) for the definitions,
§§3.2 and 3.4 (pp. 1511 and 1514) for the ratios and pair weights:
<https://math.dartmouth.edu/~carlp/mcom3362.pdf> (not read; unverified). -/
theorem reciprocalWeights_eq_iSup (F : Set (Finset ℕ)) (A : Set ℕ) :
    (∑' U : F, amicablePairWeight U) = ⨆ s : Finset F, ∑ U ∈ s, amicablePairWeight U ∧
    (∑' n : A, (n.val : ℝ≥0∞)⁻¹) = ⨆ s : Finset A, ∑ n ∈ s, (n.val : ℝ≥0∞)⁻¹ :=
  ⟨tsum_eq_iSup_sum, tsum_eq_iSup_sum⟩

end MathlibExt.NumberTheory

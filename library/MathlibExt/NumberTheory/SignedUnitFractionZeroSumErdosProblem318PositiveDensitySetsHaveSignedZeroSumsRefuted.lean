/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Set.Card
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Some sets of positive density lack vanishing signed unit fraction sums

The second question of Erdős Problem 318 asks whether every set of positive integers with positive
natural density has property $P_1$. The odd numbers together with $2$ have density $1/2$. Give $2$
sign $-1$ and every odd number sign $1$. For a finite nonempty subset containing $2$, the signed sum
has even reduced denominator; if the subset omits $2$, all its terms are positive.

## Main results

* `positiveDensitySetsHaveSignedZeroSums_refuted`: some set of positive density does not have
  property `P₁`.

## References

* T. F. Bloom, Erdős Problems, Problem #318, https://www.erdosproblems.com/318. The Erdős Problems
  record (page read 10 December 2026) notes that the claim fails for some sets of positive density,
  indeed for any such set containing exactly one even number, an observation credited there to Erdős
  via Sattler [Sa82].
-/

@[expose] public section

namespace MathlibExt.NumberTheory.SignedUnitFractionZeroSumErdosProblem318Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #318, https://www.erdosproblems.com/318. UnsolvedMath
record UM-00002044 (`EP-318`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Positive density is read as natural density `δ > 0`, the stronger hypothesis, so the refutation of
the second question is the stronger statement. Compared with the formal-conjectures statement
`ErdosProblems/318.lean` (the second question is equivalent to `erdos_318.parts.i`; no code
imported).
-/

open Filter Topology

/-- Property `P₁` of a set `A` of positive integers: for every non-constant `f : A → {-1, 1}`
some finite nonempty `S ⊆ A` has `∑_{n ∈ S} f(n)/n = 0`. -/
def HasSignedZeroSums (A : Set ℕ) : Prop :=
  ∀ f : ℕ → ℤ, (∀ n ∈ A, f n = 1 ∨ f n = -1) → (∃ m ∈ A, ∃ n ∈ A, f m ≠ f n) →
    ∃ S : Finset ℕ, S.Nonempty ∧ (S : Set ℕ) ⊆ A ∧ ∑ n ∈ S, (f n : ℚ) / n = 0

/-- Erdős Problem 318, second question: every set of positive integers with positive natural
density has property `P₁`. -/
def positiveDensitySetsHaveSignedZeroSums : Prop :=
  ∀ A : Set ℕ, 0 ∉ A →
    (∃ δ : ℝ, 0 < δ ∧ Tendsto (fun N : ℕ => ((A ∩ Set.Icc 1 N).ncard : ℝ) / N) atTop (𝓝 δ)) →
      HasSignedZeroSums A

/-- The odd numbers together with `2`. -/
private def oddsAndTwo : Set ℕ := {n | n % 2 = 1 ∨ n = 2}

/-- The counting function of `oddsAndTwo` up to `N`: `⌊(N + 1)/2⌋` odd numbers and, from `N = 2`
on, the number `2`. -/
private theorem card_oddsAndTwo_range (N : ℕ) :
    ((Finset.range (N + 1)).filter fun n => n % 2 = 1 ∨ n = 2).card =
      (N + 1) / 2 + if 2 ≤ N then 1 else 0 := by
  induction N with
  | zero => decide
  | succ N ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs with h1 h2 h2 <;>
      first
      | (rw [Finset.card_insert_of_notMem (by simp), ih]; split_ifs <;> omega)
      | (rw [ih]; split_ifs <;> omega)

private theorem ncard_oddsAndTwo_inter (N : ℕ) :
    (oddsAndTwo ∩ Set.Icc 1 N).ncard = (N + 1) / 2 + if 2 ≤ N then 1 else 0 := by
  rw [← card_oddsAndTwo_range N, ← Set.ncard_coe_finset]
  congr 1
  ext n
  simp only [oddsAndTwo, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc, Finset.coe_filter,
    Finset.mem_range]
  omega

private theorem tendsto_oddsAndTwo_density :
    Tendsto (fun N : ℕ => ((oddsAndTwo ∩ Set.Icc 1 N).ncard : ℝ) / N) atTop (𝓝 (1 / 2)) := by
  have hup : Tendsto (fun N : ℕ => 1 / 2 + (3 / 2 : ℝ) / N) atTop (𝓝 (1 / 2)) := by
    simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (3 / 2 : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    rw [le_div_iff₀ hN', ncard_oddsAndTwo_inter]
    have : N ≤ 2 * ((N + 1) / 2 + if 2 ≤ N then 1 else 0) := by split_ifs <;> omega
    have : (N : ℝ) ≤ 2 * (((N + 1) / 2 + if 2 ≤ N then 1 else 0 : ℕ) : ℝ) := by
      exact_mod_cast this
    linarith
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    rw [div_le_iff₀ hN', ncard_oddsAndTwo_inter, add_mul, div_mul_cancel₀ _ hN'.ne']
    have : 2 * ((N + 1) / 2 + if 2 ≤ N then 1 else 0) ≤ N + 3 := by split_ifs <;> omega
    have : 2 * (((N + 1) / 2 + if 2 ≤ N then 1 else 0 : ℕ) : ℝ) ≤ N + 3 := by
      exact_mod_cast this
    linarith

/-- With `f(2) = -1` and `f = 1` elsewhere, no finite nonempty subset of `oddsAndTwo` has a
vanishing signed unit fraction sum. -/
private theorem not_signedZeroSum_oddsAndTwo (S : Finset ℕ) (hS : S.Nonempty)
    (hA : (S : Set ℕ) ⊆ oddsAndTwo) :
    ∑ n ∈ S, (((if n = 2 then -1 else 1 : ℤ) : ℚ) / n) ≠ 0 := by
  have hodd : ∀ n ∈ S.erase 2, n % 2 = 1 := by
    intro n hn
    obtain ⟨hn2, hnS⟩ := Finset.mem_erase.mp hn
    rcases hA hnS with h | h
    · exact h
    · exact (hn2 h).elim
  have hpos : ∀ n ∈ S.erase 2, 0 < n := fun n hn => by have := hodd n hn; omega
  have hterm : ∀ n ∈ S.erase 2, (((if n = 2 then -1 else 1 : ℤ) : ℚ) / n) = 1 / n := by
    intro n hn
    simp [(Finset.mem_erase.mp hn).1]
  by_cases h2 : 2 ∈ S
  · -- The sum is `-1/2 + ∑_{n ∈ S \ {2}} 1/n`, and `∑ 1/n` over odd `n` is never `1/2`.
    rw [← Finset.add_sum_erase S _ h2, Finset.sum_congr rfl hterm]
    intro h
    set T := S.erase 2
    have hsum : ∑ n ∈ T, (1 : ℚ) / n = 1 / 2 := by
      have : ((if (2 : ℕ) = 2 then -1 else 1 : ℤ) : ℚ) / (2 : ℕ) = -1 / 2 := by norm_num
      rw [this] at h
      linarith
    set L := ∏ n ∈ T, n
    have hLodd : L % 2 = 1 :=
      Finset.prod_induction _ (fun m => m % 2 = 1) (fun a b ha hb => by rw [Nat.mul_mod, ha, hb])
        rfl hodd
    have hmul : (L : ℚ) * ∑ n ∈ T, (1 : ℚ) / n = ((∑ n ∈ T, ∏ m ∈ T.erase n, m : ℕ) : ℚ) := by
      rw [Finset.mul_sum]
      push_cast
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast (hpos n hn).ne'
      have hL : (L : ℚ) = ∏ m ∈ T, (m : ℚ) := by push_cast [L]; rfl
      rw [hL, ← Finset.mul_prod_erase T (fun m => (m : ℚ)) hn]
      field_simp
    rw [hsum] at hmul
    have h2L : L = 2 * ∑ n ∈ T, ∏ m ∈ T.erase n, m := by
      have : (L : ℚ) = 2 * ((∑ n ∈ T, ∏ m ∈ T.erase n, m : ℕ) : ℚ) := by linarith
      exact_mod_cast this
    omega
  · -- Without `2`, every term is positive.
    have hterm' : ∀ n ∈ S, (((if n = 2 then -1 else 1 : ℤ) : ℚ) / n) = 1 / n := by
      intro n hn
      have hn2 : n ≠ 2 := fun h => h2 (h ▸ hn)
      simp [hn2]
    rw [Finset.sum_congr rfl hterm']
    refine (Finset.sum_pos (fun n hn => ?_) hS).ne'
    have : 0 < n := by
      rcases hA hn with h | h
      · omega
      · exact (h2 (h ▸ hn)).elim
    positivity

/-- **Some sets of positive density lack vanishing signed unit fraction sums.** It is not the case
that every set of positive integers with positive natural density has property $P_1$, where a set
$A$ of positive integers has property $P_1$ when for every non-constant $f : A \to \{-1, 1\}$ some
finite nonempty $S \subseteq A$ has $\sum_{n \in S} f(n)/n = 0$.

This refutes [Erdős Problem 318's second question](positive-density-sets-have-signed-zero-s.md) (the
statement recorded as a proposition). The Erdős Problems record (page read 10 December 2026) notes
that the claim fails for some sets of positive density, indeed for any such set containing exactly
one even number, an observation credited there to Erdős via Sattler (1982).

Source: T. F. Bloom, Erdős Problems, Problem #318, https://www.erdosproblems.com/318. -/
public theorem positiveDensitySetsHaveSignedZeroSums_refuted :
    ¬ positiveDensitySetsHaveSignedZeroSums := by
  intro h
  have hA := h oddsAndTwo (by simp [oddsAndTwo]) ⟨1 / 2, by norm_num, tendsto_oddsAndTwo_density⟩
  obtain ⟨S, hS, hSA, hsum⟩ := hA (fun n => if n = 2 then -1 else 1)
    (fun n _ => by split_ifs <;> simp)
    ⟨1, by simp [oddsAndTwo], 2, by simp [oddsAndTwo], by simp⟩
  exact not_signedZeroSum_oddsAndTwo S hS hSA hsum

end MathlibExt.NumberTheory.SignedUnitFractionZeroSumErdosProblem318Wanted

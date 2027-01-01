/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Rat.Defs

import Mathlib.Tactic
import MathlibExt.NumberTheory.UpperDensityUnitSumErdosProblem298

/-!
# Bounded-gap sequences have unit sums (Erdős Problem 299)

Every strictly increasing sequence of positive integers with bounded gaps has finitely many
distinct terms whose reciprocals sum to `1`.
-/

namespace MathlibExt.NumberTheory.BoundedGapUnitSumErdosProblem299Wanted

@[expose] public section

/-!
Source: T. F. Bloom, Erdős Problems, Problem #299, https://www.erdosproblems.com/299 (status
DISPROVED (LEAN)); P. Erdős and R. L. Graham, Old and new problems and results in combinatorial
number theory (1980), p. 36. UnsolvedMath record UM-30006814 (`EP-299`), dataset
ulamai/UnsolvedMath
v1.8.0, CC BY 4.0.

The terms are positive integers and the finite sums are over sets of distinct indices. Compared with
the formal-conjectures statement `ErdosProblems/299.lean` (equivalent; no code imported).
-/

/-- Erdős Problem 299: there is an infinite sequence `a₁ < a₂ < ⋯` of positive integers with
bounded gaps `a_{i+1} - a_i = O(1)` such that no finite sum of distinct terms `1/a_i` equals `1`. -/
def boundedGapSequenceAvoidsUnitSum : Prop :=
  ∃ a : ℕ → ℕ, StrictMono a ∧ (∀ i, 0 < a i) ∧ (∃ K : ℕ, ∀ i, a (i + 1) - a i ≤ K) ∧
    ∀ S : Finset ℕ, ∑ i ∈ S, (1 : ℚ) / a i ≠ 1

end

/-- A set with bounded gaps has positive lower density. -/
private lemma lowerDensity_of_boundedGap (a : ℕ → ℕ) (ha : StrictMono a) (K : ℕ)
    (hK : ∀ i, a (i + 1) - a i ≤ K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ N : ℕ in Filter.atTop,
      δ * N ≤ ((Set.range a) ∩ Set.Icc 1 N).ncard := by
  have hK0 : 0 < K := by
    have h := hK 0
    have h' : a 0 < a (0 + 1) := ha (by omega)
    omega
  have hle : ∀ i, a i ≤ a 0 + K * i := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have := hK i
      have h' : a i < a (i + 1) := ha (by omega)
      rw [Nat.mul_succ]
      omega
  refine ⟨1 / (2 * K), by positivity, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (2 * (a 0 + K))] with N hN
  set m := (N - a 0) / K with hm
  have hsub : ((Finset.Icc 1 m).image a : Set ℕ) ⊆ (Set.range a) ∩ Set.Icc 1 N := by
    intro x hx
    simp only [Finset.coe_image, Finset.coe_Icc, Set.mem_image, Set.mem_Icc] at hx
    obtain ⟨i, ⟨hi1, him⟩, rfl⟩ := hx
    refine ⟨⟨i, rfl⟩, ?_, ?_⟩
    · exact le_trans hi1 (ha.id_le i)
    · have h1 := hle i
      have h2 : K * i ≤ N - a 0 := by
        calc K * i ≤ K * m := Nat.mul_le_mul_left K him
          _ = m * K := Nat.mul_comm _ _
          _ ≤ N - a 0 := Nat.div_mul_le_self _ _
      omega
  have hfin : ((Set.range a) ∩ Set.Icc 1 N).Finite :=
    (Set.finite_Icc 1 N).subset Set.inter_subset_right
  have hcard : (m : ℝ) ≤ ((Set.range a) ∩ Set.Icc 1 N).ncard := by
    have h := Set.ncard_le_ncard hsub hfin
    rw [Set.ncard_coe_finset, Finset.card_image_of_injective _ ha.injective,
      Nat.card_Icc] at h
    exact_mod_cast (by omega : m ≤ ((Set.range a) ∩ Set.Icc 1 N).ncard)
  refine le_trans ?_ hcard
  have hlt : N - a 0 < m * K + K := Nat.lt_div_mul_add hK0
  have hlt' : (N : ℝ) - a 0 < m * K + K := by
    have : a 0 ≤ N := by omega
    have h3 : ((N - a 0 : ℕ) : ℝ) = (N : ℝ) - a 0 := by push_cast [this]; ring
    rw [← h3]; exact_mod_cast hlt
  have hN' : (2 * (a 0 + K) : ℝ) ≤ N := by exact_mod_cast hN
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK0
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  nlinarith

/--
Resolved false: a sequence with gaps at most `K` has lower density at least `1/K`, so Bloom's
theorem (Problem 298) gives a finite set of terms with reciprocal sum `1`. erdosproblems.com/299
lists the problem as disproved. Source: T. F. Bloom, Erdős Problems, Problem #299,
https://www.erdosproblems.com/299 (status DISPROVED (LEAN)); P. Erdős and R. L. Graham, Old and new
problems and results in combinatorial number theory (1980), p. 36; resolution: T. F. Bloom, On a
density conjecture about unit fractions, arXiv:2112.03726 (2021); formalized in Lean 3 by T. F.
Bloom and B. Mehta, erdosproblems.com/299: no such sequence
exists, by the positive solution of Problem 298 (a bounded-gap sequence has positive density),
https://www.erdosproblems.com/299.
-/
public theorem boundedGapSequenceAvoidsUnitSum_refuted : ¬ boundedGapSequenceAvoidsUnitSum := by
  rintro ⟨a, ha, hpos, ⟨K, hK⟩, hno⟩
  have h0 : 0 ∉ Set.range a := by
    rintro ⟨i, hi⟩; exact (hpos i).ne' hi
  obtain ⟨δ, hδ, hev⟩ := lowerDensity_of_boundedGap a ha K hK
  obtain ⟨S, hSA, hsum⟩ :=
    UpperDensityUnitSumErdosProblem298Wanted.positiveUpperDensityHasUnitSum_holds (Set.range a)
      h0 ⟨δ, hδ, hev.frequently⟩
  classical
  have hmem : ∀ n ∈ S, ∃ i, a i = n := fun n hn => hSA hn
  let I : Finset ℕ := S.attach.image (fun n => Classical.choose (hmem n.1 n.2))
  apply hno I
  rw [Finset.sum_image]
  · refine Eq.trans (Finset.sum_congr rfl fun n _ => ?_)
      ((Finset.sum_attach S (fun n => (1 : ℚ) / n)).trans hsum)
    rw [Classical.choose_spec (hmem n.1 n.2)]
  · intro x _ y _ hxy
    have hx := Classical.choose_spec (hmem x.1 x.2)
    have hy := Classical.choose_spec (hmem y.1 y.2)
    exact Subtype.ext (by rw [← hx, ← hy]; exact congrArg a hxy)

end MathlibExt.NumberTheory.BoundedGapUnitSumErdosProblem299Wanted

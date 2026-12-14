/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Bioinformatics.Motifs.AccessibleScoreDefs
public import CSLibExt.Bioinformatics.Motifs.AccessibleScorePValue
public import CSLibExt.Bioinformatics.Motifs.AccessibleScoreRank
public import CSLibExt.Bioinformatics.Motifs.AccessibleScoreRankMachine
public import CSLibExt.Computability.Complexity.Consequences

/-! # NP-hardness of ACCESSIBLE SCORE and exact P-value computations

The input tables, natural numbers, rational numerator/denominator pairs, and signed outputs
use binary encodings. Polynomial time is the repository's Turing-machine notion, measured
in encoded input length. Algorithms are total; their specifications constrain valid inputs.

The score-to-P-value reduction compares two exact rational tails. The inverse reduction
binary-searches ranks among the `2 ^ m` equally likely words, using at most `m + 1` rank probes.

Source: H. Touzet and J.-S. Varré, *Efficient and accurate P-value computation for Position
Weight Matrices*, Algorithms for Molecular Biology 2 (2007), 15, Theorem 1 and Lemma 1,
<https://doi.org/10.1186/1748-7188-2-15>.
-/

@[expose] public section

namespace WantedExt.Biology.AccessibleScoreWanted

open Cslib.Complexity Cslib.Bioinformatics.Motifs.PWM

/-- A polynomial-time decision procedure for accessibility of nonnegative two-letter tables
collapses `P` and `NP`.

Source: derived here. -/
theorem P_eq_NP_of_accessible {g : List Bool → Bool} (hg : IsPolyTime g)
    (h : ∀ x, natAccessibleDec x = g x) : P = NP := by
  have hP : natAccessibleDec ∈ P := by
    have : natAccessibleDec = g := funext h
    rw [this]
    exact hg
  exact Set.Subset.antisymm P_subset_NP fun A hA => (natAccessibleDec_npHard A hA).mem_P hP

/-- **Exact P-values and score thresholds of position weight matrices have no polynomial-time
algorithm unless P = NP**, already for two-letter integer matrices. For every fixed rational
two-letter background `0 < a < d`, the background is normalized and every word has positive
probability; exact score-to-P-value computation admits the two-call polynomial-time reduction
above, so it has no polynomial-time algorithm unless `P = NP`. Under a uniform background, exact
P-value-to-threshold computation, with the highest-accessible-score convention, admits the
polynomial-time rank-search reduction above and likewise has no polynomial-time algorithm unless
`P = NP`.

Source: H. Touzet and J.-S. Varré, "Efficient and accurate P-value computation for Position
Weight Matrices", Algorithms for Molecular Biology 2 (2007), 15, section "Complexity of the
P-value problem": Theorem 1, the two-letter instances in the proof of Lemma 1, and the
subsections "Reduction to the From score to P-value problem" (any background giving every word
positive probability) and "Reduction to the From P-value to score problem" (uniform
background). The fixed two-letter backgrounds here combine those reductions with Lemma 1's
instances. https://doi.org/10.1186/1748-7188-2-15. -/
public theorem pValue_threshold_not_polyTime :
    (∀ a d : ℕ, 0 < a → a < d →
      MathlibExt.Probability.FiniteDist.IsDist (binaryBackground a d) ∧
      (∀ m : ℕ, ∀ w : Fin m → Bool, 0 < bgLik (binaryBackground a d) w) ∧
      PValueReduction a d ∧
      (P ≠ NP → ¬ ∃ f : List Bool → ℕ × ℕ,
        IsPolyTime f ∧ ExactPValue a d f)) ∧
    UniformThresholdReduction ∧
    (P ≠ NP → ¬ ∃ f : List Bool × (ℕ × ℕ) → Bool × ℕ,
      IsPolyTime f ∧ ExactUniformThreshold f) := by
  refine ⟨fun a d ha had => ⟨?_, ?_, ⟨?_, ?_⟩, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · refine ⟨fun b => (binaryBackground_pos ha had b).le, ?_⟩
    have hd : (d : ℝ) ≠ 0 := by exact_mod_cast (ha.trans had).ne'
    rw [Fintype.sum_bool]
    simp only [binaryBackground, ↓reduceIte, Bool.false_eq_true]
    rw [Nat.cast_sub had.le]
    field_simp
    ring
  · intro m w
    exact Finset.prod_pos fun i _ => binaryBackground_pos ha had (w i)
  · exact fun f hf => isPolyTime_accessibleViaPValue hf
  · exact fun f hf x => accessibleViaPValue_exact ha had hf x
  · rintro hne ⟨f, hf, hex⟩
    exact hne (P_eq_NP_of_accessible (isPolyTime_accessibleViaPValue hf)
      (accessibleViaPValue_exact ha had hex))
  · exact fun f hf => isPolyTime_accessibleViaThreshold hf
  · exact fun f hf x => accessibleViaThreshold_exact hf x
  · rintro hne ⟨f, hf, hex⟩
    exact hne (P_eq_NP_of_accessible (isPolyTime_accessibleViaThreshold hf)
      (accessibleViaThreshold_exact hex))

end WantedExt.Biology.AccessibleScoreWanted

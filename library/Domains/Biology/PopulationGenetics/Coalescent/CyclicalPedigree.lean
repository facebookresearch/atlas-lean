/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Quiver.ConnectedComponent
public import Mathlib.Probability.Distributions.Uniform
public import MathlibExt.Probability.KolmogorovCycleNecessity

/-!
# Cyclical pedigrees

The same two parent slots are used in every generation. Keeping the slot labels gives both
parallel arrows in the pedigree and the correct transition probabilities for a lineage.

## References

* [J. Blath, S. Kadow and M. Ortgiese, *The largest strongly connected component in Wakeley
  et al's cyclical pedigree model* (arXiv:1405.7276, §2, Proposition 2.1)][blath2014cyclical]
  (not read; unverified).
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace Domains.Biology.PopulationGenetics.Coalescent.CyclicalPedigree

/-- A pedigree on `N` individuals, with two ordered parent slots per individual. The entries
can coincide with each other or with the child. There is no generation index. -/
abbrev Parents (N : ℕ) := Fin N → Fin 2 → Fin N

/-- The uniform law on parent tables: all `2N` slots are filled independently with replacement.
For `N = 0` there is just the empty table.

Source: [J. Blath, S. Kadow and M. Ortgiese, *The largest strongly connected component in
Wakeley et al's cyclical pedigree model* (arXiv:1405.7276, §2)][blath2014cyclical]
(not read; unverified). -/
noncomputable def law (N : ℕ) : Measure (Parents N) :=
  Measure.uniformOfFinset Finset.univ

instance instIsProbabilityMeasureLaw (N : ℕ) : IsProbabilityMeasure (law N) where
  measure_univ := by
    have : Nonempty (Parents N) := ⟨fun v _ => v⟩
    rw [law, Measure.uniformOfFinset_apply]
    simp only [Set.mem_univ, Finset.filter_true, Finset.card_univ]
    exact ENNReal.div_self (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)

/-- Each labelled pedigree on `N` individuals has mass `1 / N^(2N)`, including the empty
pedigree with the convention `0^0 = 1`. -/
@[simp] theorem law_singleton {N : ℕ} (p : Parents N) :
    law N {p} = ((N : ℝ≥0∞) ^ (2 * N))⁻¹ := by
  simp [law, Parents, pow_mul]

/-- The directed multigraph of a fixed pedigree. An arrow from `v` to `w` is a slot of `v`
filled by `w`, so even a repeated parent gives two distinct arrows. -/
abbrev quiver {N : ℕ} (p : Parents N) : Quiver (Fin N) where
  Hom v w := {i : Fin 2 // p v i = w}

/-- The ancestral walk in a fixed pedigree of size `n + 1`. From `v` it follows each of the
two arrows with probability `1/2`; a repeated parent gets probability one.

Source: [J. Blath, S. Kadow and M. Ortgiese, *The largest strongly connected component in
Wakeley et al's cyclical pedigree model* (arXiv:1405.7276, §2)][blath2014cyclical]
(not read; unverified). -/
noncomputable def walk {n : ℕ} (p : Parents (n + 1)) : StochasticMatrix n where
  prob v w := ∑ i, if p v i = w then (1 : ℝ) / 2 else 0
  nonneg v w := Finset.sum_nonneg fun _ _ => by split <;> norm_num
  row_sum v := by
    rw [Finset.sum_comm]
    norm_num

/-- The possible one-step moves are exactly the arrows of the pedigree, loops included. -/
theorem walk_prob_pos_iff {n : ℕ} (p : Parents (n + 1)) (v w : Fin (n + 1)) :
    0 < (walk p).prob v w ↔ Nonempty ((quiver p).Hom v w) := by
  change 0 < (∑ i, if p v i = w then (1 : ℝ) / 2 else 0) ↔ Nonempty {i // p v i = w}
  rw [Finset.sum_pos_iff_of_nonneg (fun _ _ => by split <;> norm_num)]
  constructor
  · rintro ⟨i, _, hi⟩
    exact ⟨⟨i, by by_contra h; simp [h] at hi⟩⟩
  · rintro ⟨⟨i, hi⟩⟩
    exact ⟨i, Finset.mem_univ i, by norm_num [hi]⟩

end Domains.Biology.PopulationGenetics.Coalescent.CyclicalPedigree

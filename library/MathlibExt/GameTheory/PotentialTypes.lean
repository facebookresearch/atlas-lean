/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.PotentialGame

/-!
# Ordinal, generalized ordinal and weighted potentials

For real-valued costs and a player type with decidable equality, a potential can track
strict cost improvements in both directions or just in the direction from cost to
potential. A weighted potential instead tracks differences up to a positive factor for
each player; with all factors equal to one this is exactness. None of the definitions
requires finitely many players or strategies, or nonempty strategy types.

## References

* Dov Monderer and Lloyd S. Shapley, *Potential Games*, Games and Economic Behavior 14(1)
  (1996), 124–143, §2 (definitions of ordinal, generalized ordinal and weighted potentials).
  We use costs and strict decreases rather than payoffs and strict increases.
  https://doi.org/10.1006/game.1996.0044
* The ordinal-potential comparison on pairs uses the same unilateral-profile argument as
  `isExactPotential_iff_forall_eq_off` in `MathlibExt.GameTheory.PotentialGameComparison`.
-/

@[expose] public section

namespace MathlibExt.GameTheory.PotentialGame

variable {ι : Type*} [DecidableEq ι] {S : ι → Type*}

/-- **Ordinal potential.** For a player type with decidable equality, `Φ` is an ordinal
potential for the real costs `cost` if, for every profile `s`, player `i` and strategy
`a : S i`, replacing `s i` by `a` strictly decreases `cost i` if and only if it strictly
decreases `Φ` (Monderer–Shapley 1996, §2, in cost form). -/
def IsOrdinalPotential (cost : ι → (∀ i, S i) → ℝ) (Φ : (∀ i, S i) → ℝ) : Prop :=
  ∀ s i (a : S i), cost i (Function.update s i a) < cost i s ↔ Φ (Function.update s i a) < Φ s

/-- **Generalized ordinal potential.** For a player type with decidable equality, `Φ` is
a generalized ordinal potential for the real costs `cost` if every strictly improving
unilateral move strictly decreases `Φ`. The converse implication is not required:
unilateral cost ties need not be potential ties (Monderer–Shapley 1996, §2, in cost form). -/
def IsGeneralizedOrdinalPotential (cost : ι → (∀ i, S i) → ℝ) (Φ : (∀ i, S i) → ℝ) : Prop :=
  ∀ ⦃t s⦄, ImprovingMove cost t s → Φ t < Φ s

/-- **Weighted potential.** For a player type with decidable equality, `Φ` is a weighted
potential for the real costs `cost` and weights `w` if every `w i` is strictly positive
and each unilateral deviation of `i` changes `cost i` by `w i` times the change in `Φ`,
with both changes taken as new minus old (Monderer–Shapley 1996, §2, equation (2.2)). -/
def IsWeightedPotential (cost : ι → (∀ i, S i) → ℝ) (Φ : (∀ i, S i) → ℝ) (w : ι → ℝ) : Prop :=
  (∀ i, 0 < w i) ∧ ∀ s i (a : S i),
    cost i (Function.update s i a) - cost i s = w i * (Φ (Function.update s i a) - Φ s)

variable {cost : ι → (∀ i, S i) → ℝ} {Φ : (∀ i, S i) → ℝ} {w : ι → ℝ}

/-- **Ordinal comparisons on unilateral pairs.** For a player type with decidable
equality, `Φ` is ordinal for `cost` if and only if `cost i t < cost i s` is equivalent
to `Φ t < Φ s` whenever `s` and `t` agree away from `i`, including identical profiles. -/
theorem isOrdinalPotential_iff_forall_eq_off :
    IsOrdinalPotential cost Φ ↔
      ∀ i s t, (∀ j, j ≠ i → s j = t j) → (cost i t < cost i s ↔ Φ t < Φ s) := by
  constructor
  · intro h i s t hst
    have ht : Function.update s i (t i) = t := Function.update_eq_iff.mpr ⟨rfl, hst⟩
    simpa only [ht] using h s i (t i)
  · intro h s i a
    exact h i s (Function.update s i a) fun j hj => (Function.update_of_ne hj a s).symm

/-- **Generalized ordinal comparisons by update.** For a player type with decidable
equality, `Φ` is generalized ordinal for `cost` if and only if updating any player's
strategy to one that strictly lowers its cost strictly lowers `Φ`. -/
theorem isGeneralizedOrdinalPotential_iff_forall_update :
    IsGeneralizedOrdinalPotential cost Φ ↔
      ∀ s i (a : S i),
        cost i (Function.update s i a) < cost i s → Φ (Function.update s i a) < Φ s := by
  constructor
  · intro h s i a ha
    exact h ⟨i, a, rfl, ha⟩
  · intro h t s hts
    obtain ⟨i, a, rfl, ha⟩ := hts
    exact h s i a ha

/-- **Weighted potentials as exact potentials for divided costs.** For a player type
with decidable equality, `Φ` is weighted for `cost` with `w` if and only if every
`w i` is positive and `Φ` is exact for costs `cost i s / w i`. -/
theorem isWeightedPotential_iff_isExactPotential_div :
    IsWeightedPotential cost Φ w ↔
      (∀ i, 0 < w i) ∧ IsExactPotential (fun i s => cost i s / w i) Φ := by
  unfold IsWeightedPotential IsExactPotential
  refine and_congr_right fun hw => forall_congr' fun s => forall_congr' fun i =>
    forall_congr' fun a => ?_
  rw [← sub_div, div_eq_iff (hw i).ne', mul_comm (w i)]

/-- **Unit weights and exact potentials.** For a player type with decidable equality,
`Φ` is a weighted potential for `cost` with every weight equal to `1` if and only if
it is an exact potential for `cost` (Monderer–Shapley 1996, §2). -/
theorem isWeightedPotential_one_iff_isExactPotential :
    IsWeightedPotential cost Φ (fun _ => 1) ↔ IsExactPotential cost Φ := by
  simp [isWeightedPotential_iff_isExactPotential_div]

end MathlibExt.GameTheory.PotentialGame

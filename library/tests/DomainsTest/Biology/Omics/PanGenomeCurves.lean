/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Omics.PanGenomeCurves
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-! # Tests for the pan-genome and core-genome size curves

Three genomes and five gene families, with the presence table

| genome | family 0 | family 1 | family 2 | family 3 | family 4 |
|---|---|---|---|---|---|
| `0` | yes | yes | no | no | yes |
| `1` | yes | yes | yes | no | no |
| `2` | yes | no | no | yes | yes |

so the frequencies are `m = (3, 2, 1, 1, 2)`: family `0` is core, families `1` and `4` are
accessory and families `2` and `3` are unique.

* Ground truth from the definition: along the ordering `0, 1, 2` the pan curve is `0, 3, 4, 5` and
  the core curve `5, 3, 2, 1` for `k = 0, 1, 2, 3`; along the reverse ordering `2, 1, 0` they are
  `0, 3, 5, 5` and `5, 3, 1, 1`. Both end at the five families and the one core family, and
  stay there for `k > 3`.
* The increments along `0, 1, 2` are `3, 1, 1`, and along `2, 1, 0` they are `3, 2, 0`: the last
  genome added, `0`, brings no new family.
* Over the three 2-element sets of genomes the pan-genome sizes sum to `13` and the core-genome
  sizes to `5`, so the averages are `13 / 3` and `5 / 3`; the closed forms give the same values.
* A second table with the same frequency spectrum (one family in all three genomes, two in two,
  two in one) has the same sums, as the spectrum theorem says.
* Without its hypothesis, the value of the pan curve at `k = n` is not the number of families: a
  family absent from every genome is not counted.
* With one genome, the core and the unique families coincide. -/

namespace Domains.Biology.Omics.PanGenomeCurves.Tests

open Finset sizeCurves
open scoped BigOperators

/-- The presence table: `presence g f` when genome `g` contains a member of family `f`. -/
def presence : Fin 3 → Fin 5 → Bool :=
  ![![true, true, false, false, true], ![true, true, true, false, false],
    ![true, false, false, true, true]]

/-- The presence relation of the table. -/
def R (g : Fin 3) (f : Fin 5) : Prop := presence g f = true

instance : DecidableRel R := fun g f => inferInstanceAs (Decidable (presence g f = true))

/-! ### Frequencies and the classification of the families -/

example : ∀ f, frequency R f = ![3, 2, 1, 1, 2] f := by decide

example : coreFamilies R = {0} := by decide

example : accessoryFamilies R = {1, 4} := by decide

example : uniqueFamilies R = {2, 3} := by decide

/-! ### The curves along two orderings -/

/-- The ordering `0, 1, 2`. -/
def σ₁ : Fin 3 ≃ Fin 3 := Equiv.refl _

/-- The reverse ordering `2, 1, 0`. -/
def σ₂ : Fin 3 ≃ Fin 3 := Fin.revPerm

example : sizeCurves R σ₁ 0 = (0, 5) := by decide
example : sizeCurves R σ₁ 1 = (3, 3) := by decide
example : sizeCurves R σ₁ 2 = (4, 2) := by decide
example : sizeCurves R σ₁ 3 = (5, 1) := by decide
example : sizeCurves R σ₁ 7 = (5, 1) := by decide

example : sizeCurves R σ₂ 1 = (3, 3) := by decide
example : sizeCurves R σ₂ 2 = (5, 1) := by decide
example : sizeCurves R σ₂ 3 = (5, 1) := by decide

/-- The increments of the pan curve given by the theorem, along `0, 1, 2`: `3, 1, 1`. -/
example : (sizeCurves R σ₁ 1).1 = (sizeCurves R σ₁ 0).1 + 3 ∧
    (sizeCurves R σ₁ 2).1 = (sizeCurves R σ₁ 1).1 + 1 ∧
    (sizeCurves R σ₁ 3).1 = (sizeCurves R σ₁ 2).1 + 1 := by
  have h := (monotone_antitone_increment R σ₁).2.2.2
  refine ⟨(h 0 (by decide)).trans ?_, (h 1 (by decide)).trans ?_, (h 2 (by decide)).trans ?_⟩ <;>
    decide

/-- Along `2, 1, 0` the last genome, `0`, brings no new family. -/
example : (sizeCurves R σ₂ 3).1 = (sizeCurves R σ₂ 2).1 + 0 :=
  ((monotone_antitone_increment R σ₂).2.2.2 2 (by decide)).trans (by decide)

/-- The core curve stays below the pan curve along `2, 1, 0`. -/
example : ∀ k ∈ Icc 1 3, (sizeCurves R σ₂ k).2 ≤ (sizeCurves R σ₂ k).1 := fun k hk =>
  (monotone_antitone_increment R σ₂).2.2.1 k (mem_Icc.1 hk).1 (mem_Icc.1 hk).2

/-- Every family of the table is present in some genome, so the curves end at the five families
and the one core family, along both orderings. -/
example : sizeCurves R σ₁ 3 = (5, 1) ∧ sizeCurves R σ₂ 3 = (5, 1) := by
  have hR : ∀ f, ∃ g, R g f := by decide
  have hcore : #(coreFamilies R) = 1 := by decide
  rw [at_card R σ₁ hR, at_card R σ₂ hR, hcore]
  simp

/-! ### Expected sizes of a random 2-element set of genomes -/

theorem sum_pan_two : ∑ A ∈ powersetCard 2 univ, pan R A = 13 := by decide

theorem sum_core_two : ∑ A ∈ powersetCard 2 univ, core R A = 5 := by decide

/-- The brute-force average of the pan-genome size over the three 2-element sets. -/
theorem expect_pan_two : 𝔼 A ∈ powersetCard 2 (univ : Finset (Fin 3)), (pan R A : ℝ) = 13 / 3 := by
  rw [expect_eq_sum_div_card, ← Nat.cast_sum, sum_pan_two, card_powersetCard, card_univ,
    Fintype.card_fin]
  norm_num [Nat.choose]

/-- The brute-force average of the core-genome size over the three 2-element sets. -/
theorem expect_core_two :
    𝔼 A ∈ powersetCard 2 (univ : Finset (Fin 3)), (core R A : ℝ) = 5 / 3 := by
  rw [expect_eq_sum_div_card, ← Nat.cast_sum, sum_core_two, card_powersetCard, card_univ,
    Fintype.card_fin]
  norm_num [Nat.choose]

/-- The closed forms give the same averages: `5 - 2 / 3` and `(3 + 1 + 1) / 3`. -/
example : (∑ f, (1 - ((Fintype.card (Fin 3) - frequency R f).choose 2 : ℝ) /
      (Fintype.card (Fin 3)).choose 2)) = 13 / 3 ∧
    (∑ f, ((frequency R f).choose 2 : ℝ) / (Fintype.card (Fin 3)).choose 2) = 5 / 3 := by
  have hm : ∀ f, frequency R f = ![3, 2, 1, 1, 2] f := by decide
  simp only [Fin.sum_univ_five, hm, Fintype.card_fin]
  norm_num [Nat.choose]

example : 𝔼 A ∈ powersetCard 2 (univ : Finset (Fin 3)), (pan R A : ℝ) =
      ∑ f, (1 - ((Fintype.card (Fin 3) - frequency R f).choose 2 : ℝ) /
        (Fintype.card (Fin 3)).choose 2) :=
  (expect_pan_core R (by decide)).1

/-! ### The same frequency spectrum, another table

Family `0` in all three genomes, families `1` and `4` in genomes `1` and `2`, families `2` and `3`
in genome `0` only: the spectrum is again two unique families, two in two genomes and one core
family. -/

/-- The second presence table. -/
def presence' : Fin 3 → Fin 5 → Bool :=
  ![![true, false, true, true, false], ![true, true, false, false, true],
    ![true, true, false, false, true]]

/-- The presence relation of the second table. -/
def R' (g : Fin 3) (f : Fin 5) : Prop := presence' g f = true

instance : DecidableRel R' := fun g f => inferInstanceAs (Decidable (presence' g f = true))

example : ∀ j ∈ Icc 1 3, #{f | frequency R f = j} = #{f | frequency R' f = j} := by decide

/-- The tables differ: along `0, 1, 2` the second one has the pan curve `0, 3, 5, 5`. -/
example : sizeCurves R' σ₁ 2 = (5, 1) ∧ sizeCurves R σ₁ 2 = (4, 2) := by decide

example : ∑ A ∈ powersetCard 2 univ, pan R' A = 13 ∧
    ∑ A ∈ powersetCard 2 univ, core R' A = 5 := by decide

example : 𝔼 A ∈ powersetCard 2 (univ : Finset (Fin 3)), (pan R' A : ℝ) = 13 / 3 ∧
    𝔼 A ∈ powersetCard 2 (univ : Finset (Fin 3)), (core R' A : ℝ) = 5 / 3 := by
  obtain ⟨hpan, hcore⟩ := expect_eq_of_spectrum_eq R R' rfl (by decide) (k := 2) (by norm_num)
  exact ⟨hpan ▸ expect_pan_two, hcore ▸ expect_core_two⟩

/-! ### A family absent from every genome -/

/-- The first table with family `4` removed from every genome. -/
def R'' (g : Fin 3) (f : Fin 5) : Prop := presence g f = true ∧ f ≠ 4

instance : DecidableRel R'' := fun g f => inferInstanceAs (Decidable (presence g f = true ∧ f ≠ 4))

/-- The pan curve ends at four of the five families. -/
example : (sizeCurves R'' σ₁ 3).1 = 4 ∧ ¬∀ f, ∃ g, R'' g f := by decide

/-! ### One genome -/

/-- One genome, which contains both families. -/
def R₁ (_ : Fin 1) (_ : Fin 2) : Prop := True

instance : DecidableRel R₁ := fun _ _ => inferInstanceAs (Decidable True)

example : coreFamilies R₁ = univ ∧ uniqueFamilies R₁ = univ ∧ accessoryFamilies R₁ = ∅ := by
  decide

end Domains.Biology.Omics.PanGenomeCurves.Tests

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Linkage
public import Domains.Biology.PopulationGenetics.Selection
public import Mathlib.Data.Option.Defs
import Mathlib.Tactic.Ring

/-!
# A rare inversion in a two-locus continent–island model

We use the ATLAS page `af_34a9eed96fa0f7167a56b752` as the statement. A migrant carries `ab`.
The inversion carries `AB` and shares its viability but is transmitted intact. Thus its frequency
at the next census is its frequency immediately after selection. We apply haploid selection to
five types to obtain the multiplier before evaluating it at zero inversion frequency. In
particular, this evaluation does not divide by the frequency of an absent type.
-/

@[expose] public section

open MathlibExt.Biology.PopulationGenetics.Linkage
open MathlibExt.Biology.PopulationGenetics.Selection

namespace Domains.Biology.PopulationGenetics.RareInversion

/-- Multiplicative viabilities of `AB`, `Ab`, `aB`, `ab`, where `true` denotes the locally
favoured allele at each locus. The two advantages are `sA` and `sB` relative to baseline one. -/
noncomputable def islandViability (sA sB : ℝ) (g : Bool × Bool) : ℝ :=
  (if g.1 then 1 + sA else 1) * (if g.2 then 1 + sB else 1)

/-- Standard haplotype frequencies after replacing fraction `m` by `ab` migrants. The input
`x` excludes the inversion, so it need not sum to one. -/
noncomputable def islandMigration (m : ℝ) (x : Bool × Bool → ℝ) (g : Bool × Bool) : ℝ :=
  (1 - m) * x g + if g = (false, false) then m else 0

/-- Per-generation multiplier of an intact `AB` inversion with initial frequency `u`,
standard frequencies `x`, viabilities `w` and migration rate `m`. The denominator includes
both the standard chromosomes and the surviving fraction of the inversion after migration. -/
noncomputable def inversionMultiplier (m : ℝ) (x w : Bool × Bool → ℝ) (u : ℝ) : ℝ :=
  (1 - m) * w (true, true) /
    (meanFitness (islandMigration m x) w + (1 - m) * w (true, true) * u)

/-- For any positive viabilities `w`, let `x` and `u` be nonnegative zygote frequencies of
standard haplotypes and the inversion, respectively, with total one. After `ab` migration at
rate `0 ≤ m < 1`, the five-type mean fitness is positive. Haploid selection gives the inversion
(`none`) the frequency `inversionMultiplier m x w u * u`, which is passed on unchanged.
The inversion has the viability of `AB`; `some g` denotes a standard haplotype. Derived here. -/
theorem inversion_one_generation {m u : ℝ} {x w : Bool × Bool → ℝ}
    (hm : m ∈ Set.Ico 0 1) (hx : ∀ g, 0 ≤ x g) (hu : 0 ≤ u) (ht : ∑ g, x g + u = 1)
    (hw : ∀ g, 0 < w g) :
    let z := Option.elim' ((1 - m) * u) (islandMigration m x)
    let v := Option.elim' (w (true, true)) w
    0 < meanFitness z v ∧ select z v none = inversionMultiplier m x w u * u := by
  intro z v
  have hm' := (sub_pos.mpr hm.2).le
  have hz : ∀ i, 0 ≤ z i := by
    rintro (_ | g)
    · exact mul_nonneg hm' hu
    · change 0 ≤ islandMigration m x g
      exact add_nonneg (mul_nonneg hm' (hx g)) (ite_nonneg hm.1 le_rfl)
  have ht' : ∑ i, z i = 1 := by
    rw [Fintype.sum_option]
    simp only [z, Option.elim'_none, Option.elim'_some, islandMigration, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [eq_sub_iff_add_eq.mpr ht]
    ring
  have hv : ∀ i, 0 < v i := by
    rintro (_ | g)
    · exact hw (true, true)
    · exact hw g
  refine ⟨meanFitness_pos hz ht' hv, ?_⟩
  simp only [select, meanFitness, Fintype.sum_option, z, v, Option.elim'_none,
    Option.elim'_some, inversionMultiplier]
  ring

/-- At a resident equilibrium with positive `AB` frequency, nonnegative haplotype frequencies
summing to one, `ab` migration rate `0 ≤ m < 1` and positive multiplicative advantages `sA`,
`sB`, the rare inversion multiplier is `(1 - m) w_AB` divided by the resident mean fitness
after migration, for any real recombination parameter `r`. It exceeds one if recombination reduces
the selected `AB` frequency and is one at complete linkage. Kirkpatrick and Barton assume
`0 ≤ r ≤ 1/2`; the statement for arbitrary real `r` is derived here.

Source: ATLAS page `af_34a9eed96fa0f7167a56b752`, which credits [M. Kirkpatrick and N. Barton,
*Chromosome inversions, local adaptation and speciation* (Fig. 1, p. 420; (1)–(2), p. 421;
p. 422) (not read; unverified)][kirkpatrick2006inversions]. -/
theorem rare_inversion_growth {m sA sB r : ℝ} {x : Bool × Bool → ℝ}
    (hx : ∀ g, 0 ≤ x g) (ht : ∑ g, x g = 1) (hAB : 0 < x (true, true))
    (hm : m ∈ Set.Ico 0 1) (hA : 0 < sA) (hB : 0 < sB)
    (heq : recombine r (select (islandMigration m x) (islandViability sA sB)) = x) :
    let w := islandViability sA sB
    let z := islandMigration m x
    let y := select z w
    let L := inversionMultiplier m x w 0
    L = (1 - m) * w (true, true) / meanFitness z w ∧
      (x (true, true) < y (true, true) → 1 < L) ∧ (r = 0 → L = 1) := by
  intro w z y L
  have hw : ∀ g, 0 < w g := by
    rintro ⟨a, b⟩
    cases a <;> cases b <;> simp only [w, islandViability] <;> positivity
  have hmean := (inversion_one_generation hm hx (le_refl (0 : ℝ)) (by simpa using ht) hw).1
  simp only [meanFitness, Fintype.sum_option, Option.elim'_none, Option.elim'_some,
    mul_zero, zero_mul, zero_add] at hmean
  have hL : L = (1 - m) * w (true, true) / meanFitness z w := by
    simp [L, inversionMultiplier, z]
  have hy : y (true, true) = L * x (true, true) := by
    rw [hL]
    change islandMigration m x (true, true) * w (true, true) / meanFitness z w = _
    rw [show islandMigration m x (true, true) = (1 - m) * x (true, true) by simp [islandMigration]]
    ring
  refine ⟨hL, ?_, ?_⟩
  · intro h
    apply (mul_lt_mul_iff_left₀ hAB).mp
    rwa [one_mul, ← hy]
  · intro hr
    have hsum : ∑ g, y g = 1 := sum_select (show 0 < meanFitness z w from hmean).ne'
    have hfix : recombine r y (true, true) = x (true, true) := congrFun heq _
    rw [recombine_eq_sub hsum, hr, mul_zero, zero_mul, sub_zero, hy] at hfix
    exact mul_right_cancel₀ hAB.ne' (hfix.trans (one_mul _).symm)

end Domains.Biology.PopulationGenetics.RareInversion

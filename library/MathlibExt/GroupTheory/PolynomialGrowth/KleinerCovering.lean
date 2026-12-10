/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Embedding
public import Mathlib.Data.Finset.Max
public import Mathlib.Basic.Rel.Separated
public import MathlibExt.GroupTheory.PolynomialGrowth.KleinerBasic

/-!
# Separated nets in word balls

For a finite generating family `P` of a group `G`, a maximal `2ρ`-separated subset `Z` of the ball
`B(1, R)` gives a cover of `B(1, R)` by the balls `B(z, 2ρ)`, `z ∈ Z`; the balls `B(z, ρ)` are
pairwise disjoint, which bounds both the number of centres and the overlap of the enlarged balls
`B(z, s)` in terms of the growth function. This is the covering step of B. Kleiner, *A new proof
of Gromov's theorem on groups of polynomial growth*, J. Amer. Math. Soc. 23 (2010), 815–829, §3.

## Main definitions

* `MathlibExt.GroupTheory.PolynomialGrowth.Harmonic.ballAt`: the word ball `B(z, r) = z B(1, r)`.
* `MathlibExt.GroupTheory.PolynomialGrowth.Harmonic.IsSeparated`: distinct points of `Z` are at
  word distance more than `r`.

## Main results

* `MathlibExt.GroupTheory.PolynomialGrowth.Harmonic.exists_separated_cover`: a `2ρ`-separated
  subset of `B(1, R)` whose `2ρ`-balls cover `B(1, R)`.
* `MathlibExt.GroupTheory.PolynomialGrowth.Harmonic.card_mul_growth_le`: `|Z| γ(ρ) ≤ γ(R + ρ)`.
* `MathlibExt.GroupTheory.PolynomialGrowth.Harmonic.card_filter_mul_growth_le`: at most
  `γ(s + ρ) / γ(ρ)` of the balls `B(z, s)` contain a given point.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.PolynomialGrowth.Harmonic

open Group

variable {G ι : Type*} [Group G] [Finite ι] {P : Generators G ι}

variable (P) in
/-- The word ball `B(z, r) = {y | |z⁻¹ y|_P ≤ r}`, the left translate by `z` of `B(1, r)`. -/
noncomputable def ballAt (z : G) (r : ℕ) : Finset G :=
  (ball P r).map (Equiv.mulLeft z).toEmbedding

theorem mem_ballAt {z y : G} {r : ℕ} : y ∈ ballAt P z r ↔ z⁻¹ * y ∈ ball P r := by
  simp only [ballAt, Finset.mem_map_equiv]
  rfl

theorem mul_mem_ballAt {z y : G} {r : ℕ} : z * y ∈ ballAt P z r ↔ y ∈ ball P r := by
  rw [mem_ballAt, inv_mul_cancel_left]

theorem card_ballAt (z : G) (r : ℕ) : (ballAt P z r).card = P.growth r := by
  rw [ballAt, Finset.card_map, card_ball]

theorem ballAt_subset_ball {z : G} {R : ℕ} (hz : z ∈ ball P R) (r : ℕ) :
    ballAt P z r ⊆ ball P (R + r) := fun y hy => by
  have := mul_mem_ball hz (mem_ballAt.1 hy)
  rwa [mul_inv_cancel_left] at this

theorem ballAt_subset_ballAt {x z : G} {s : ℕ} (h : x⁻¹ * z ∈ ball P s) (r : ℕ) :
    ballAt P z r ⊆ ballAt P x (s + r) := fun y hy => by
  rw [mem_ballAt] at hy ⊢
  have := mul_mem_ball h hy
  rwa [mul_assoc, mul_inv_cancel_left] at this

variable (P) in
/-- A set `Z` is `r`-separated if distinct points `z, z'` of `Z` satisfy `|z⁻¹ z'|_P > r`. -/
abbrev IsSeparated (r : ℕ) (Z : Finset G) : Prop :=
  SetRel.IsSeparated {(x, y) | x⁻¹ * y ∈ ball P r} (Z : Set G)

theorem IsSeparated.disjoint {ρ : ℕ} {Z : Finset G} (hZ : IsSeparated P (2 * ρ) Z) :
    (Z : Set G).PairwiseDisjoint fun z => ballAt P z ρ := by
  intro z hz z' hz' hne
  refine Finset.disjoint_left.2 fun y hy hy' => hZ hz hz' hne ?_
  have := mul_mem_ball (mem_ballAt.1 hy) (inv_mem_ball.2 (mem_ballAt.1 hy'))
  rw [two_mul]
  simpa [mul_assoc] using this

/-- **Separated nets.** For all `ρ R`, there is a `2ρ`-separated subset `Z` of `B(1, R)` such that
every `x ∈ B(1, R)` satisfies `|z⁻¹ x|_P ≤ 2ρ` for some `z ∈ Z`. -/
theorem exists_separated_cover (ρ R : ℕ) :
    ∃ Z ⊆ ball P R, IsSeparated P (2 * ρ) Z ∧
      ∀ x ∈ ball P R, ∃ z ∈ Z, z⁻¹ * x ∈ ball P (2 * ρ) := by
  classical
  set S := (ball P R).powerset.filter (IsSeparated P (2 * ρ))
  have hS : S.Nonempty := ⟨∅, by simp [S, IsSeparated, SetRel.IsSeparated]⟩
  obtain ⟨Z, hZS, hmax⟩ := S.exists_max_image Finset.card hS
  simp only [S, Finset.mem_filter, Finset.mem_powerset] at hZS hmax
  refine ⟨Z, hZS.1, hZS.2, fun x hx => ?_⟩
  by_contra! hcov
  have hxZ : x ∉ Z := fun hxZ => hcov x hxZ (by simp)
  have hsep : IsSeparated P (2 * ρ) (insert x Z) := by
    intro z hz z' hz' hne
    simp only [Finset.mem_coe, Finset.mem_insert] at hz hz'
    rcases hz with rfl | hz <;> rcases hz' with rfl | hz'
    · exact absurd rfl hne
    · intro h
      exact hcov z' hz' (by simpa using inv_mem_ball.2 h)
    · exact hcov z hz
    · exact hZS.2 hz hz' hne
  have := hmax (insert x Z) ⟨Finset.insert_subset hx hZS.1, hsep⟩
  rw [Finset.card_insert_of_notMem hxZ] at this
  omega

/-- **Number of centres.** A `2ρ`-separated subset `Z` of `B(1, R)` satisfies
`|Z| γ(ρ) ≤ γ(R + ρ)`. -/
theorem card_mul_growth_le {ρ R : ℕ} {Z : Finset G} (hZR : Z ⊆ ball P R)
    (hZ : IsSeparated P (2 * ρ) Z) : Z.card * P.growth ρ ≤ P.growth (R + ρ) := by
  classical
  have hcard := Finset.card_biUnion hZ.disjoint
  simp only [card_ballAt, Finset.sum_const, smul_eq_mul] at hcard
  rw [← hcard, ← card_ball]
  refine Finset.card_le_card (Finset.biUnion_subset.2 fun z hz => ?_)
  exact ballAt_subset_ball (hZR hz) ρ

open scoped Classical in
/-- **Bounded overlap.** If `Z` is `2ρ`-separated, then for every `x` and `s` at most
`γ(s + ρ) / γ(ρ)` points `z ∈ Z` satisfy `|z⁻¹ x|_P ≤ s`. -/
theorem card_filter_mul_growth_le {ρ : ℕ} {Z : Finset G} (hZ : IsSeparated P (2 * ρ) Z)
    (x : G) (s : ℕ) :
    (Z.filter fun z => z⁻¹ * x ∈ ball P s).card * P.growth ρ ≤ P.growth (s + ρ) := by
  have hcard := Finset.card_biUnion (t := fun z => ballAt P z ρ)
    (hZ.disjoint.subset (Finset.coe_subset.2
      (Finset.filter_subset (fun z => z⁻¹ * x ∈ ball P s) Z)))
  simp only [card_ballAt, Finset.sum_const, smul_eq_mul] at hcard
  rw [← hcard, ← card_ballAt x]
  refine Finset.card_le_card (Finset.biUnion_subset.2 fun z hz => ?_)
  refine ballAt_subset_ballAt ?_ ρ
  have := inv_mem_ball.2 (Finset.mem_filter.1 hz).2
  simpa using this

end MathlibExt.GroupTheory.PolynomialGrowth.Harmonic

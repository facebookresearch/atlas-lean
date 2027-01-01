/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ShiftedZetaMoments.Energy
public import MathlibExt.NumberTheory.ShiftedZetaMoments.IndependentCoordinates

/-!
# Multiplying mean-square bounds over disjoint sets of primes

Record a set of coordinates, a logarithmic bound on indices, and an upper bound on
the mean square in exponential form. For products over disjoint coordinate sets the
logarithmic bounds add. The resulting estimate on the real line needs a length
restriction only on the final product.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.ShiftedZetaMoments

open Finset
open scoped BigOperators

/-- For every finite coordinate set containing `S`, the function `F` is majorized with
logarithmic index bound `D` by a function of the coordinates in `S` whose mean square
is at most `exp H`. -/
def BlockBound (S : Finset ℕ) (D H : ℝ) (F : ℝ → ℂ) : Prop :=
  ∀ P : Finset ℕ, S ⊆ P → ∃ G : (P → Fin 4) → ℂ, Majorizes D F G ∧
    DependsOn G {p : P | (p : ℕ) ∈ S} ∧ (𝔼 w, ‖G w‖ ^ 2) ≤ Real.exp H

namespace BlockBound

variable {S U : Finset ℕ} {D E H K : ℝ} {F F' : ℝ → ℂ}

/-- A function with a block bound is continuous by `Majorizes.continuous`. -/
theorem continuous (h : BlockBound S D H F) : Continuous F := by
  obtain ⟨_, h, _⟩ := h S (Subset.refl _)
  exact h.continuous

/-- Given `BlockBound S D H F`, `T > 0` and `2D ≤ log T`, the mean-square comparison
`Majorizes.integral_le` bounds the integral of `‖F‖²` on `[T,2T]` by `5 T exp H`. -/
theorem integral_le (h : BlockBound S D H F) {T : ℝ} (hT : 0 < T) (hD : 2 * D ≤ Real.log T) :
    (∫ t in T..2 * T, ‖F t‖ ^ 2) ≤ 5 * T * Real.exp H := by
  obtain ⟨_, hm, _, he⟩ := h S (Subset.refl _)
  exact (hm.integral_le hT hD).trans (mul_le_mul_of_nonneg_left he (by positivity))

/-- The constant one needs no coordinates and both logarithmic bounds can be zero. -/
theorem one : BlockBound ∅ 0 0 (fun _ => 1) := by
  intro P _
  exact ⟨fun _ => 1, by simpa using Majorizes.const P (zero_le_one' ℝ), fun _ _ _ => rfl,
    by simp⟩

/-- For disjoint coordinate sets, multiply the functions and add both logarithmic bounds. -/
theorem mul (h : BlockBound S D H F) (h' : BlockBound U E K F') (hd : Disjoint S U) :
    BlockBound (S ∪ U) (D + E) (H + K) (fun t => F t * F' t) := by
  intro P hp
  obtain ⟨g, hg, dg, ag⟩ := h P (union_subset_iff.mp hp).1
  obtain ⟨f, hf, df, af⟩ := h' P (union_subset_iff.mp hp).2
  refine ⟨fun w => g w * f w, hg.mul hf, ?_, ?_⟩
  · intro x y hxy
    simp only [dg (x := x) (y := y) fun i hi => hxy i (mem_union_left U hi),
      df (x := x) (y := y) fun i hi => hxy i (mem_union_right S hi)]
  · have d₁ : DependsOn (fun w => ‖g w‖ ^ 2) {p : P | (p : ℕ) ∈ S} :=
      fun x y h => by simp only [dg h]
    have d₂ : DependsOn (fun w => ‖f w‖ ^ 2) {p : P | (p : ℕ) ∈ S}ᶜ := by
      intro x y hxy
      simp only [df (x := x) (y := y) fun i hi => hxy i (disjoint_right.mp hd hi)]
    simp only [norm_mul, mul_pow, expect_mul_compl d₁ d₂, Real.exp_add]
    exact mul_le_mul ag af (expect_nonneg fun _ _ => sq_nonneg _) (Real.exp_pos _).le

/-- For a finite family of block bounds on pairwise disjoint coordinate sets, both
logarithmic bounds for the product are sums of the respective bounds. -/
theorem prod {ι : Type*} (s : Finset ι) (V : ι → Finset ℕ) (d a : ι → ℝ)
    (f : ι → ℝ → ℂ) (hd : (s : Set ι).PairwiseDisjoint V)
    (h : ∀ i ∈ s, BlockBound (V i) (d i) (a i) (f i)) :
    BlockBound (s.biUnion V) (∑ i ∈ s, d i) (∑ i ∈ s, a i) (fun t => ∏ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one
  | @insert i s hi ih =>
    rw [coe_insert, Set.pairwiseDisjoint_insert] at hd
    simp only [prod_insert hi, sum_insert hi, biUnion_insert]
    refine (h i (mem_insert_self ..)).mul (ih hd.1 fun j hj => h j (mem_insert_of_mem hj)) ?_
    refine disjoint_left.mpr fun p hp hp' => ?_
    obtain ⟨j, hj, h'⟩ := mem_biUnion.mp hp'
    exact disjoint_left.mp (hd.2 j hj (by rintro rfl; contradiction)) hp h'

end BlockBound

end MathlibExt.NumberTheory.ShiftedZetaMoments

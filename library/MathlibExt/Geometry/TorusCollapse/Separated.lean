/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.TorusCollapse.OrbitGrowth
import Mathlib.Order.Preorder.Finite

/-!
# Selecting separated translates at a fixed height

A maximal separated subset covers a finite family by displacement
balls. At a height maximizing the count in the small ball, growth
gives a family large enough to select many translates at every
height under consideration.
-/

namespace MathlibExt.Geometry.TorusCollapse.Axis

local notation "E(" n ")" => EuclideanSpace ℝ (Fin n)
local notation "D(" n ")" => Fin n → ℤ

variable {n : ℕ} {l ε : ℝ} (A : Axis n l ε)

/-- At any parameter and nonnegative radius, a finite family of
shifts has a subset giving pairwise separated translates. The family
size is at most the subset size times the displacement ball size. -/
public theorem select (t : ℝ) {r : ℝ} (hr : 0 ≤ r) (S : Finset (D(n))) :
    ∃ T ⊆ S, S.card ≤ T.card * (A.ball t r).card ∧
      ∀ i ∈ T, ∀ j ∈ T, i ≠ j → r ≤ A.G.distance (A.σ t + shift i) (A.σ t + shift j) := by
  classical
  let P := fun T : Finset (D(n)) =>
    ∀ i ∈ T, ∀ j ∈ T, i ≠ j → r ≤ A.G.distance (A.σ t + shift i) (A.σ t + shift j)
  let F := S.powerset.filter P
  have hf : F.Nonempty := ⟨∅, by simp [F, P]⟩
  obtain ⟨T, hT, hmax⟩ := F.exists_maximal hf
  obtain ⟨ht, hp⟩ := Finset.mem_filter.mp hT
  have hts := Finset.mem_powerset.mp ht
  refine ⟨T, hts, ?_, hp⟩
  let N := fun i => (A.ball t r).image (i + ·)
  have hsub : S ⊆ T.biUnion N := by
    intro j hj
    by_contra hn
    have h (i) (hi : i ∈ T) :
        r < A.G.distance (A.σ t + shift i) (A.σ t + shift j) := by
      rw [A.between]
      by_contra! h'
      exact hn (Finset.mem_biUnion.mpr
        ⟨i, hi, Finset.mem_image.mpr ⟨_, A.mem_ball.mpr h', add_sub_cancel _ _⟩⟩)
    have hi : insert j T ∈ F := by
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.insert_subset hj hts), ?_⟩
      intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with rfl | haT <;>
        rcases Finset.mem_insert.mp hb with rfl | hbT
      · exact (hab rfl).elim
      · rw [A.bounds.symm]
        exact (h b hbT).le
      · exact (h a haT).le
      · exact hp _ haT _ hbT hab
    have hj' := hmax hi (Finset.subset_insert _ _) (Finset.mem_insert_self _ _)
    have hh := h j hj'
    rw [A.G.distance_self] at hh
    exact hh.not_ge hr
  apply ((Finset.card_le_card hsub).trans Finset.card_biUnion_le).trans
  simpa [smul_eq_mul] using Finset.sum_le_card_nsmul T (fun i => (N i).card)
    (A.ball t r).card (fun _ _ => Finset.card_image_le)

/-- Suppose `m` is a power of three, `r > 0`, all residues have lifts of
displacement at most `r` at `s`, and the radius-`r` ball at `t` has at most
as many shifts as at `s`. Among shifts of displacement at most `2 * m * r`
at `s`, at least `m ^ n` give pairwise `r`-separated translates at `t`. -/
public theorem separated {r s t : ℝ} (hr : 0 < r) {m a : ℕ} (hm : m = 3 ^ a)
    (hu : ∀ v : Fin n → ZMod 3, ∃ k, reduce k = v ∧ A.displacement s k ≤ r)
    (ht : (A.ball t r).card ≤ (A.ball s r).card) :
    ∃ T ⊆ A.ball s (2 * m * r), m ^ n ≤ T.card ∧
      ∀ i ∈ T, ∀ j ∈ T, i ≠ j → r ≤ A.G.distance (A.σ t + shift i) (A.σ t + shift j) := by
  obtain ⟨T, hT, hc, hs⟩ := A.select t hr.le (A.ball s (2 * m * r))
  refine ⟨T, hT, ?_, hs⟩
  have hpos : 0 < (A.ball s r).card := Finset.card_pos.mpr ⟨_, A.zero_mem s hr.le⟩
  apply Nat.le_of_mul_le_mul_left _ hpos
  rw [mul_comm _ T.card]
  exact ((A.growth hr.le hu hm).trans hc).trans (Nat.mul_le_mul_left _ ht)

end MathlibExt.Geometry.TorusCollapse.Axis

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.RamseyInducedSizes.GraphRowLabels
import Mathlib.Tactic.Linarith

/-!
# Balance and size windows for complete augmentations

The reservoir constraint is imposed after inserting the last candidate. Its edge increment
includes internal edges and edges into the other switching petals.
-/

namespace MathlibExt.GraphTheory.RamseyInducedSizes

open Finset

private theorem entries_remaining {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (x U D : Finset (Fin n)) (hD : D ⊆ U) :
    entries G.Adj x (U \ D) + entries G.Adj x D = entries G.Adj x U := by
  have hs ⦃i j⦄ : G.Adj i j → G.Adj j i := G.adj_symm
  rw [entries_swap G.Adj hs x (U \ D), entries_swap G.Adj hs x D, entries_swap G.Adj hs x U,
    ← entries_union_left G.Adj disjoint_sdiff_self_left, sdiff_union_of_subset hD]

/-- A successful balance check at a row and at its final candidate controls the balance of
all `s+1` petals together, and the full augmented edge count lies in the common translated
window of radius `(2u+B₂)√m` about the row's base. -/
public theorem graph_augmented_windows {n k m d e : ℕ} (F : InnerFrame n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {δ g μ w : ℝ} (c : InnerConstants k δ g)
    (hp : WalkProfile F G k d e μ w (Real.sqrt m) c.u c.A) (D : Finset (Fin n)) (hD : D ⊆ F.U)
    {i : ℕ} (hi : i ≤ F.s) {x : Finset (Fin n)} (hx : x ∈ F.Y) (hm : 0 < m)
    (hrow : |(entries G.Adj (F.V i) D : ℝ) - F.s * μ| ≤ c.B₁ * m)
    (hcan : |(entries G.Adj x D : ℝ) - μ| ≤ c.B₂ * Real.sqrt m) :
    |(entries G.Adj ((insert x (F.path.chosen i)).biUnion id) (F.U \ D) : ℝ) -
      (F.s + 1 : ℕ) * (d - μ)| ≤ (c.B₁ + c.B₂) * m ∧
    |(edgesIn G (F.base D i ∪ x) : ℝ) - (F.height G D i + ((e + d + w) - μ))| ≤
      (2 * c.u + c.B₂) * Real.sqrt m := by
  have hx' : x ∈ F.active := mem_union_right _ hx
  have hd := F.disjoint_union_of_notMem hx' (F.chosen_sub hi)
    (fun ht => disjoint_left.mp F.fresh hx ((F.path.state i hi).1 ht))
  have hb := hp.offset_window hx' (F.state_card_le hi (fun p hp' => (hp.petal p hp').1))
  have hcan' := abs_le.mp hcan
  constructor
  · rw [biUnion_insert, id_eq, entries_union_left G.Adj hd]
    have hr₁ := congrArg (Nat.cast : ℕ → ℝ) (entries_remaining G x F.U D hD)
    have hr₂ := congrArg (Nat.cast : ℕ → ℝ) (entries_remaining G (F.V i) F.U D hD)
    rw [(hp.petal x hx').2.2.1] at hr₁
    rw [(hp.union_mean hi).2] at hr₂
    push_cast at hr₁ hr₂ ⊢
    have hm' : Real.sqrt m ≤ m := by
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      apply (Real.sqrt_le_iff).mpr
      refine ⟨Nat.cast_nonneg _, ?_⟩
      nlinarith only [mul_le_mul_of_nonneg_left hm1 (Nat.cast_nonneg m)]
    have hB := c.positive.2.2.2.2.2.2.2.1
    have hle := mul_le_mul_of_nonneg_left hm' hB.le
    obtain ⟨hlo,hhi⟩ := abs_le.mp hrow
    dsimp only [InnerFrame.V] at hr₂ hlo hhi
    apply abs_le.mpr
    constructor <;> linarith only [hr₁,hr₂,hle,hlo,hhi,hcan'.1,hcan'.2]
  · have he := congrArg (Int.cast : ℤ → ℝ) (F.augmented_eq G hD hi hx)
    simp only [InnerFrame.label,Int.cast_add,Int.cast_sub,Int.cast_natCast] at he
    change |(edgesIn G (F.base D i ∪ x) : ℝ) - ((edgesIn G (F.base D i) : ℝ) + _)| ≤ _
    have ho := abs_le.mp hb
    apply abs_le.mpr
    constructor <;> linarith only [he,ho.1,ho.2,hcan'.1,hcan'.2]

end MathlibExt.GraphTheory.RamseyInducedSizes

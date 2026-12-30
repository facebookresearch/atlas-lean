/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.StanleyStembridge.Blocks
import Mathlib.Logic.Equiv.Fintype

/-!
# The fixed ambient graph of a part

Remove just the cross-level pairs of a displayed part from the graph. Independent relabelings
of its two classes preserve the remaining graph. Attaching the original comparisons recovers
the initial incomparability graph.
-/

namespace StanleyStembridge.Listing.Block

open SimpleGraph Bicolored

variable {V : Type*} {L : Listing V} {m n : ℕ}

/-- Ordered pair of vertices on opposite levels of the displayed part. -/
@[expose] public def Cross (b : Block L m n) (x y : V) : Prop :=
  L.part x = b.slot ∧ L.part y = b.slot ∧ L.level x ≠ L.level y

/-- The fixed graph on the whole ambient vertex set, excluding cross-level pairs of this part. -/
@[expose] public def base (b : Block L m n) : SimpleGraph V where
  Adj x y := L.graph.Adj x y ∧ ¬ b.Cross x y
  symm := ⟨fun _ _ ⟨h,hn⟩ => ⟨h.symm, fun ⟨hy,hx,he⟩ => hn ⟨hx,hy,he.symm⟩⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

/-- A row vertex and a column vertex are on opposite levels of the part. -/
public theorem cross_row_col (b : Block L m n) (i : Fin m) (j : Fin n) :
    b.Cross (b.row i) (b.col j) := by
  refine ⟨(b.row_spec i).1, (b.col_spec j).1, ?_⟩
  rw [(b.row_spec i).2, (b.col_spec j).2]
  rcases b.adjacent with h | h <;> omega

/-- The cross relation is symmetric. -/
public theorem Cross.symm {b : Block L m n} {x y : V} (h : b.Cross x y) : b.Cross y x :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

/-- On a cross pair, the attachment makes the two vertices adjacent exactly when their
bicolored comparison is absent. -/
public theorem attached_pair {b : Block L m n} {H : Finset (Fin m × Fin n)}
    {i : Fin m} {j : Fin n} :
    (attach b.base b.row b.col H).Adj (b.row i) (b.col j) ↔ (i,j) ∉ H := by
  constructor
  · rintro (h | h)
    · exact (h.2 (b.cross_row_col i j)).elim
    · obtain ⟨_, ⟨a,c,hn,ha,hc⟩ | ⟨a,c,_,ha,_⟩⟩ := (fromRel_adj ..).mp h
      · rwa [b.row.injective ha, b.col.injective hc]
      · exact (b.row_ne_col a j ha.symm).elim
  · intro hn
    exact .inr ((fromRel_adj ..).mpr ⟨b.row_ne_col i j, .inl ⟨i,j,hn,rfl,rfl⟩⟩)

/-- Away from cross pairs an attachment leaves the original graph unchanged. -/
public theorem attached_other {b : Block L m n} {H : Finset (Fin m × Fin n)} {x y : V}
    (hxy : ¬ b.Cross x y) : (attach b.base b.row b.col H).Adj x y ↔ L.graph.Adj x y := by
  constructor
  · rintro (h | h)
    · exact h.1
    · obtain ⟨_, ⟨a,c,_,rfl,rfl⟩ | ⟨a,c,_,rfl,rfl⟩⟩ := (fromRel_adj ..).mp h
      · exact (hxy (b.cross_row_col a c)).elim
      · exact (hxy (b.cross_row_col a c).symm).elim
  · exact fun h => .inl ⟨h,hxy⟩

open Classical in
/-- Bicolored edges of the original part are its cross-level comparisons. -/
@[expose] public noncomputable def seed (b : Block L m n) : Finset (Fin m × Fin n) :=
  Finset.univ.filter fun p => ¬ L.graph.Adj (b.row p.1) (b.col p.2)

/-- Reattaching its own cross comparisons recovers the original graph. -/
public theorem attach_seed (b : Block L m n) : attach b.base b.row b.col b.seed = L.graph := by
  classical
  ext x y
  by_cases h : b.Cross x y
  · obtain ⟨i,j,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := b.cross_cases h.1 h.2.1 h.2.2
    · simp [attached_pair, seed]
    · rw [adj_comm _ (b.col j), adj_comm L.graph (b.col j)]
      simp [attached_pair, seed]
  · exact attached_other h

private theorem permute (b : Block L m n) (a : Equiv.Perm (Fin m)) (c : Equiv.Perm (Fin n)) :
    ∃ g : Equiv.Perm V, (∀ i, g (b.row i) = b.row (a i)) ∧ (∀ j, g (b.col j) = b.col (c j)) ∧
      ∀ x y, b.base.Adj x y ↔ b.base.Adj (g x) (g y) := by
  classical
  let R := a.viaFintypeEmbedding b.row
  let C := c.viaFintypeEmbedding b.col
  let g := R.trans C
  have disrc (i) : b.row i ∉ Set.range b.col := fun ⟨j,he⟩ => b.row_ne_col i j he.symm
  have discr (j) : b.col j ∉ Set.range b.row := fun ⟨i,he⟩ => b.row_ne_col i j he
  have hr (i) : g (b.row i) = b.row (a i) := by
    change C (R (b.row i)) = _
    rw [show R (b.row i) = _ from a.viaFintypeEmbedding_apply_image b.row i]
    exact c.viaFintypeEmbedding_apply_notMem_range _ (disrc _)
  have hc (j) : g (b.col j) = b.col (c j) := by
    change C (R (b.col j)) = _
    rw [show R (b.col j) = _ from a.viaFintypeEmbedding_apply_notMem_range _ (discr j)]
    exact c.viaFintypeEmbedding_apply_image b.col j
  have rest {x} (h₁ : x ∉ Set.range b.row) (h₂ : x ∉ Set.range b.col) : g x = x := by
    change C (R x) = x
    rw [show R x = x from a.viaFintypeEmbedding_apply_notMem_range _ h₁]
    exact c.viaFintypeEmbedding_apply_notMem_range _ h₂
  have fixed {x} (h : L.part x ≠ b.slot) : g x = x :=
    rest (fun ⟨i,he⟩ => h (he ▸ (b.row_spec i).1)) (fun ⟨j,he⟩ => h (he ▸ (b.col_spec j).1))
  have metaEq (x) : L.part (g x) = L.part x ∧ L.level (g x) = L.level x := by
    by_cases h₁ : x ∈ Set.range b.row
    · obtain ⟨i,rfl⟩ := h₁; rw [hr]
      exact ⟨(b.row_spec _).1.trans (b.row_spec _).1.symm,
        (b.row_spec _).2.trans (b.row_spec _).2.symm⟩
    by_cases h₂ : x ∈ Set.range b.col
    · obtain ⟨i,rfl⟩ := h₂; rw [hc]
      exact ⟨(b.col_spec _).1.trans (b.col_spec _).1.symm,
        (b.col_spec _).2.trans (b.col_spec _).2.symm⟩
    simp [rest h₁ h₂]
  have crossEq (x y) : b.Cross (g x) (g y) ↔ b.Cross x y := by
    simp only [Cross, (metaEq _).1, (metaEq _).2]
  have beforeEq {x y} (hn : ¬ b.Cross x y) : L.Before (g x) (g y) ↔ L.Before x y := by
    simp only [Before, (metaEq _).1, (metaEq _).2]
    by_cases he : L.part x = L.part y
    · by_cases hl : L.level x + 1 = L.level y
      · have ho : L.part x ≠ b.slot := fun hx => hn ⟨hx, he ▸ hx, by omega⟩
        rw [fixed ho, fixed (he ▸ ho : L.part y ≠ b.slot)]
      · simp [hl]
    · simp [he]
  refine ⟨g, hr, hc, fun x y => ?_⟩
  by_cases hn : b.Cross x y
  · simp only [base, crossEq, hn, not_true_eq_false, and_false]
  · have hn' : ¬ b.Cross y x := fun h => hn h.symm
    simp only [base, graph, crossEq, beforeEq hn, beforeEq hn', ne_eq, g.injective.eq_iff]

/-- The polynomial of the original listing is the nonnegative matching-probability combination
of the ambient attachments of the complete-row graphs for any mixed block with `m ≤ n`. -/
public theorem replace_polynomial [Fintype V] (K : Type*) [Fintype K] (b : Block L m n)
    (hmn : m ≤ n) :
    poly K ℚ L.graph = ∑ k : Fin (m + 1), matchingProbability b.seed k •
      poly K ℚ (attach b.base b.row b.col (firstRows k ×ˢ Finset.univ)) := by
  have same {x y : V} (hne : x ≠ y) (he : L.level x = L.level y) : b.base.Adj x y := by
    simp [base, graph, Before, Cross, he, hne]
  rw [← b.attach_seed]
  exact attach_replacement K hmn _ _ _ _
    (fun i j h => same (b.row.injective.ne h) ((b.row_spec i).2.trans (b.row_spec j).2.symm))
    (fun i j h => same (b.col.injective.ne h) ((b.col_spec i).2.trans (b.col_spec j).2.symm))
    b.row_ne_col b.permute

end StanleyStembridge.Listing.Block

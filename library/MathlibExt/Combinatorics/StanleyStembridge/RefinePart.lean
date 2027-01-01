/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.StanleyStembridge.BlockGraph

/-!
# Replacing a rectangular part by one-level parts

Three consecutive positions suffice: the column class in the middle, and the selected and
unselected rows on either side. Their order is reversed when the row class is on the higher
level. This strictly decreases the number of differently leveled pairs sharing a part.
-/

namespace StanleyStembridge.Listing

open Bicolored SimpleGraph

open Classical in
/-- Pairs of differently leveled vertices still belonging to one part. -/
@[expose] public noncomputable def mixedPairs {V : Type*} [Fintype V]
    (L : Listing V) : Finset (V × V) :=
  Finset.univ.filter fun p => L.part p.1 = L.part p.2 ∧ L.level p.1 ≠ L.level p.2

namespace Block

variable {V : Type*} {L : Listing V} {m n : ℕ}

open Classical in
private noncomputable def tier (b : Block L m n) (S : Finset (Fin m)) (x : V) : ℕ :=
  if x ∈ Set.range b.row then
    if (∃ i ∈ S, b.row i = x) ↔ b.rl < b.cl then 0 else 2
  else 1

private theorem tier_le (b : Block L m n) (S : Finset (Fin m)) (x : V) : tier b S x ≤ 2 := by
  unfold tier; split_ifs <;> omega

private theorem tier_row (b : Block L m n) (S : Finset (Fin m)) (i : Fin m) :
    tier b S (b.row i) = if i ∈ S ↔ b.rl < b.cl then 0 else 2 := by
  classical
  simp [tier, b.row.injective.eq_iff]

private theorem tier_col (b : Block L m n) (S : Finset (Fin m)) (j : Fin n) :
    tier b S (b.col j) = 1 := by
  have hn : b.col j ∉ Set.range b.row := fun ⟨i,hi⟩ => b.row_ne_col i j hi
  simp [tier, hn]

private theorem tier_out (b : Block L m n) (S : Finset (Fin m)) {x : V} (hx : L.part x ≠ b.slot) :
    tier b S x = 1 := by
  have hn : x ∉ Set.range b.row := fun ⟨i,hi⟩ => hx (hi ▸ (b.row_spec i).1)
  simp [tier, hn]

/-- Refine a displayed part into three ordered tiers so exactly the rows in `S` are comparable
with all column vertices. No vertex is added or removed. -/
public noncomputable def refinePart (b : Block L m n) (S : Finset (Fin m)) : Listing V where
  level := L.level
  part x := 3 * L.part x + tier b S x
  edge := L.edge
  levels_close x y h := L.levels_close x y (by
    have hx := tier_le b S x; have hy := tier_le b S y; omega)

private theorem refine_pair {b : Block L m n} {S : Finset (Fin m)} {i : Fin m} {j : Fin n} :
    (b.refinePart S).graph.Adj (b.row i) (b.col j) ↔ i ∉ S := by
  classical
  have hn := b.row_ne_col i j
  simp only [graph, Before, refinePart, (b.row_spec i).1, (b.row_spec i).2,
    (b.col_spec j).1, (b.col_spec j).2, tier_row, tier_col]
  rcases b.adjacent with h | h
  · have hlt : b.rl < b.cl := by omega
    by_cases hS : i ∈ S <;> simp [hS, hlt, hn] <;> omega
  · have hlt : ¬ b.rl < b.cl := by omega
    by_cases hS : i ∈ S <;> simp [hS, hlt, hn] <;> omega

private theorem refine_other (b : Block L m n) (S : Finset (Fin m)) {x y : V} (hn : ¬ b.Cross x y) :
    (b.refinePart S).Before x y ↔ L.Before x y := by
  simp only [Before, refinePart]
  have hx := tier_le b S x; have hy := tier_le b S y
  by_cases hp : L.part x = L.part y
  · by_cases h : L.part x = b.slot
    · have he : L.level x = L.level y := Classical.byContradiction fun hh => hn ⟨h, hp ▸ h, hh⟩
      omega
    · rw [tier_out b S h, tier_out b S (hp ▸ h : L.part y ≠ b.slot), hp]
      simp
  · omega

/-- The refined listing has precisely the graph obtained by attaching the union of complete
rows `S` to the ambient graph. -/
public theorem refine_graph (b : Block L m n) (S : Finset (Fin m)) :
    (b.refinePart S).graph = attach b.base b.row b.col (S ×ˢ Finset.univ) := by
  ext x y
  by_cases h : b.Cross x y
  · obtain ⟨i,j,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := b.cross_cases h.1 h.2.1 h.2.2
    · simp [refine_pair, attached_pair]
    · rw [adj_comm _ (b.col j), adj_comm (attach ..) (b.col j)]
      simp [refine_pair, attached_pair]
  · rw [attached_other h]
    simp only [graph, refine_other b S h, refine_other b S (fun hh => h hh.symm : ¬ b.Cross y x)]

/-- Refining a block with two nonempty classes strictly decreases the number of mixed pairs. -/
public theorem mixedPairs_refine_lt [Fintype V] (b : Block L m n) (S : Finset (Fin m))
    (hm : 0 < m) (hn : 0 < n) : (b.refinePart S).mixedPairs.card < L.mixedPairs.card := by
  classical
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  constructor
  · rintro ⟨x,y⟩ hp
    obtain ⟨he, hne⟩ := (Finset.mem_filter.mp hp).2
    have h₁ := b.tier_le S x; have h₂ := b.tier_le S y
    change 3 * L.part x + tier b S x = 3 * L.part y + tier b S y at he
    have hp' : L.part x = L.part y := by omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp', hne⟩
  · let i : Fin m := ⟨0,hm⟩
    let j : Fin n := ⟨0,hn⟩
    have hcross := b.cross_row_col i j
    have hmem : (b.row i,b.col j) ∈ L.mixedPairs := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hcross.1.trans hcross.2.1.symm, hcross.2.2⟩
    intro he
    have hp := (Finset.mem_filter.mp (he.symm.subset hmem)).2.1
    change 3 * L.part (b.row i) + tier b S (b.row i) =
      3 * L.part (b.col j) + tier b S (b.col j) at hp
    rw [(b.row_spec _).1, (b.col_spec _).1, tier_row, tier_col] at hp
    split_ifs at hp <;> omega

end Block
end StanleyStembridge.Listing

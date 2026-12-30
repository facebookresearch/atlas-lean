/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SlantDefs

/-!
# SLANT: degrees and acyclicity of a filling

Two facts about the diagonals of a filled Slant board that both halves of the NP-completeness of
SLANT use.

* `ncard_neighborSet_diagGraph`: the number of diagonals adjacent to a vertex, as a sum over the
  four squares around it.
* `isAcyclic_diagGraph`: a filling has no cycle when its vertices carry parents and ranks such that
  every diagonal joins a vertex to its parent and the rank decreases along it.

Source: derived here.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.Slant

/-- **Adjacency in a filling.** Two lattice points are joined by a diagonal of the filling `d` of
the `H × W` squares if and only if they are the two ends of the diagonal of some square.

Source: derived here. -/
theorem diagGraph_adj_iff {H W : ℕ} {d : ℕ → ℕ → Bool} {u v : ℕ × ℕ} :
    (diagGraph H W d).Adj u v ↔ ∃ r < H, ∃ c < W,
      (d r c = true ∧ (u = (r, c) ∧ v = (r + 1, c + 1) ∨ v = (r, c) ∧ u = (r + 1, c + 1))) ∨
        (d r c = false ∧ (u = (r, c + 1) ∧ v = (r + 1, c) ∨ v = (r, c + 1) ∧ u = (r + 1, c))) := by
  rw [diagGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, ⟨r, hr, c, hc, h⟩ | ⟨r, hr, c, hc, h⟩⟩ <;> refine ⟨r, hr, c, hc, ?_⟩ <;> tauto
  · rintro ⟨r, hr, c, hc, ⟨hd, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨hd, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩⟩
    · exact ⟨by simp, Or.inl ⟨r, hr, c, hc, Or.inl ⟨hd, rfl, rfl⟩⟩⟩
    · exact ⟨by simp, Or.inr ⟨r, hr, c, hc, Or.inl ⟨hd, rfl, rfl⟩⟩⟩
    · exact ⟨by simp, Or.inl ⟨r, hr, c, hc, Or.inr ⟨hd, rfl, rfl⟩⟩⟩
    · exact ⟨by simp, Or.inr ⟨r, hr, c, hc, Or.inr ⟨hd, rfl, rfl⟩⟩⟩

/-- **The number of diagonals adjacent to a vertex.** For the filling `d` of the `H × W` squares,
the number of neighbors of `(r, c)` is the number of the squares among the four around it, below
right, below left, above right and above left, that lie on the board and whose diagonal ends at
`(r, c)`.

Source: derived here. -/
theorem ncard_neighborSet_diagGraph (H W : ℕ) (d : ℕ → ℕ → Bool) (r c : ℕ) :
    ((diagGraph H W d).neighborSet (r, c)).ncard =
      (if r < H ∧ c < W ∧ d r c = true then 1 else 0) +
      (if r < H ∧ (0 < c ∧ c - 1 < W) ∧ d r (c - 1) = false then 1 else 0) +
      (if (0 < r ∧ r - 1 < H) ∧ c < W ∧ d (r - 1) c = false then 1 else 0) +
      (if (0 < r ∧ r - 1 < H) ∧ (0 < c ∧ c - 1 < W) ∧ d (r - 1) (c - 1) = true
        then 1 else 0) := by
  classical
  have hm (p : Prop) [Decidable p] (x y : ℕ × ℕ) :
      y ∈ (if p then ({x} : Finset (ℕ × ℕ)) else ∅) ↔ p ∧ y = x := by
    split_ifs with h <;> simp [h]
  have hcard (p : Prop) [Decidable p] (x : ℕ × ℕ) :
      (if p then ({x} : Finset (ℕ × ℕ)) else ∅).card = if p then 1 else 0 := by
    split_ifs <;> simp
  have key : (diagGraph H W d).neighborSet (r, c) =
      (((if r < H ∧ c < W ∧ d r c = true then {(r + 1, c + 1)} else ∅) ∪
        (if r < H ∧ (0 < c ∧ c - 1 < W) ∧ d r (c - 1) = false then {(r + 1, c - 1)} else ∅)) ∪
        ((if (0 < r ∧ r - 1 < H) ∧ c < W ∧ d (r - 1) c = false then {(r - 1, c + 1)} else ∅) ∪
        (if (0 < r ∧ r - 1 < H) ∧ (0 < c ∧ c - 1 < W) ∧ d (r - 1) (c - 1) = true
          then {(r - 1, c - 1)} else ∅)) : Finset (ℕ × ℕ)) := by
    ext ⟨a, b⟩
    rw [SimpleGraph.mem_neighborSet, diagGraph_adj_iff, Finset.mem_coe]
    simp only [Finset.mem_union, hm, Prod.mk.injEq]
    constructor
    · rintro ⟨r', hr, c', hc, ⟨hd, ⟨⟨rfl, rfl⟩, rfl, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl, rfl⟩⟩ |
        ⟨hd, ⟨⟨rfl, rfl⟩, rfl, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl, rfl⟩⟩⟩
      · exact Or.inl (Or.inl ⟨⟨hr, hc, hd⟩, rfl, rfl⟩)
      · exact Or.inr (Or.inr (by simpa using ⟨hr, hc, hd⟩))
      · exact Or.inl (Or.inr (by simpa using ⟨hr, hc, hd⟩))
      · exact Or.inr (Or.inl (by simpa using ⟨hr, hc, hd⟩))
    · rintro ((⟨⟨hr, hc, hd⟩, rfl, rfl⟩ | ⟨⟨hr, ⟨h0, hc⟩, hd⟩, rfl, rfl⟩) |
        (⟨⟨⟨h0, hr⟩, hc, hd⟩, rfl, rfl⟩ | ⟨⟨⟨h0, hr⟩, ⟨h1, hc⟩, hd⟩, rfl, rfl⟩))
      · exact ⟨r, hr, c, hc, Or.inl ⟨hd, Or.inl ⟨⟨rfl, rfl⟩, rfl, rfl⟩⟩⟩
      · exact ⟨r, hr, c - 1, hc, Or.inr ⟨hd, Or.inl ⟨⟨rfl, by omega⟩, rfl, rfl⟩⟩⟩
      · exact ⟨r - 1, hr, c, hc, Or.inr ⟨hd, Or.inr ⟨⟨rfl, rfl⟩, by omega, rfl⟩⟩⟩
      · exact ⟨r - 1, hr, c - 1, hc, Or.inl ⟨hd, Or.inr ⟨⟨rfl, rfl⟩, by omega, by omega⟩⟩⟩
  rw [key, Set.ncard_coe_finset, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
    Finset.card_union_of_disjoint, hcard, hcard, hcard, hcard, ← add_assoc]
  · refine Finset.disjoint_left.mpr fun y h₁ h₂ => ?_
    rw [hm] at h₁ h₂
    have := congrArg Prod.snd (h₁.2.symm.trans h₂.2)
    simp only at this
    omega
  · refine Finset.disjoint_left.mpr fun y h₁ h₂ => ?_
    rw [hm] at h₁ h₂
    have := congrArg Prod.snd (h₁.2.symm.trans h₂.2)
    simp only at this
    omega
  · refine Finset.disjoint_left.mpr fun y h₁ h₂ => ?_
    simp only [Finset.mem_union, hm] at h₁ h₂
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;>
      · have := congrArg Prod.fst (h₁.2.symm.trans h₂.2)
        simp only at this
        omega

-- A graph is acyclic when every edge joins a vertex to its parent, the parent having the smaller
-- rank: on a cycle, a vertex of largest rank would have two parents.
private theorem isAcyclic_of_parent {V α : Type*} [LinearOrder α] {G : SimpleGraph V}
    (par : V → V) (rk : V → α)
    (h : ∀ u v, G.Adj u v → (par u = v ∧ rk v < rk u) ∨ (par v = u ∧ rk u < rk v)) :
    G.IsAcyclic := by
  classical
  intro a p hp
  obtain ⟨v, hv, hmax⟩ := p.support.toFinset.exists_max_image rk
    ⟨a, List.mem_toFinset.mpr p.start_mem_support⟩
  have hv' := List.mem_toFinset.mp hv
  let q := p.rotate v hv'
  have hq : q.IsCycle := hp.rotate hv'
  have hle (i : ℕ) : rk (q.getVert i) ≤ rk v :=
    hmax _ (List.mem_toFinset.mpr ((p.mem_support_rotate_iff v hv').mp (q.getVert_mem_support i)))
  have hpar (i : ℕ) (ha : G.Adj v (q.getVert i)) : par v = q.getVert i :=
    ((h _ _ ha).resolve_right fun hr => (hle i).not_gt hr.2).1
  exact hq.snd_ne_penultimate ((hpar 1 (q.adj_snd hq.not_nil)).symm.trans
    (hpar (q.length - 1) (q.adj_penultimate hq.not_nil).symm))

/-- **A filling without cycles.** The filling `d` of the `H × W` squares has no cycle when its
lattice points carry parents and ranks such that, for every square, one end of its diagonal is the
parent of the other and has the smaller rank.

Source: derived here. -/
theorem isAcyclic_diagGraph {α : Type*} [LinearOrder α] {H W : ℕ} {d : ℕ → ℕ → Bool}
    (par : ℕ × ℕ → ℕ × ℕ) (rk : ℕ × ℕ → α)
    (h₁ : ∀ r < H, ∀ c < W, d r c = true →
      (par (r, c) = (r + 1, c + 1) ∧ rk (r + 1, c + 1) < rk (r, c)) ∨
        (par (r + 1, c + 1) = (r, c) ∧ rk (r, c) < rk (r + 1, c + 1)))
    (h₀ : ∀ r < H, ∀ c < W, d r c = false →
      (par (r, c + 1) = (r + 1, c) ∧ rk (r + 1, c) < rk (r, c + 1)) ∨
        (par (r + 1, c) = (r, c + 1) ∧ rk (r, c + 1) < rk (r + 1, c))) :
    (diagGraph H W d).IsAcyclic := by
  refine isAcyclic_of_parent par rk fun u v huv => ?_
  obtain ⟨r, hr, c, hc, ⟨hd, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨hd, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩⟩ :=
    diagGraph_adj_iff.mp huv
  · exact h₁ r hr c hc hd
  · exact (h₁ r hr c hc hd).symm
  · exact h₀ r hr c hc hd
  · exact (h₀ r hr c hc hd).symm

end MetaMathlibExt.Complexity.NPComplete.Slant

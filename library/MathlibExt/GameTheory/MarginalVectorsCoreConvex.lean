/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ConvexGame
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Tactic.Linarith

/-!
# Games whose marginal vectors are core allocations are convex

A transferable-utility game `v` on a finite set of players is convex as soon as the marginal
vector of every order of arrival is a core allocation
(`CoopGame.isConvex_of_forall_isCoreAllocation_marginalVector`). Together with
`CoopGame.IsConvex.isCoreAllocation_marginalVector`, this characterizes the convex games by their
marginal vectors.

## Main statements

* `CoopGame.isConvex_of_forall_isCoreAllocation_marginalVector`: if the marginal vector of every
  order of arrival is a core allocation, the game is convex.
* `MarginalVectorsCoreConvexWanted.convex_of_marginal_vectors_mem_core`: the same statement for a
  nonempty set of players, with the marginal vectors written out.

## Implementation notes

The proof applies the core inequality for `S` to an order of arrival that lists `S ∩ T`, then
`T \ S`, then `S \ T`, then the other players.
-/

public section

namespace MathlibExt.GameTheory.ShapleyValue

open Finset MathlibExt.GameTheory.BondarevaShapleyWanted

namespace CoopGame

variable {Player : Type*} [Fintype Player] [DecidableEq Player]

omit [DecidableEq Player] in
/-- For finite sets of players `P₁ ⊆ P₂ ⊆ P₃`, some order of arrival has the prefixes `P₁`, `P₂`
and `P₃`, of lengths `|P₁|`, `|P₂|` and `|P₃|`. -/
private theorem exists_orderPrefix_eq_of_subset (P₁ P₂ P₃ : Finset Player) (h₁₂ : P₁ ⊆ P₂)
    (h₂₃ : P₂ ⊆ P₃) :
    ∃ e : Fin (Fintype.card Player) ≃ Player, orderPrefix e P₁.card = P₁ ∧
      orderPrefix e P₂.card = P₂ ∧ orderPrefix e P₃.card = P₃ := by
  classical
  set L₁ := P₁.toList
  set L₂ := (P₂ \ P₁).toList
  set L₃ := (P₃ \ P₂).toList
  set L₄ := (univ \ P₃).toList
  set L := L₁ ++ (L₂ ++ (L₃ ++ L₄)) with hL
  have hmem : ∀ x, x ∈ L := by
    intro x
    simp only [hL, L₁, L₂, L₃, L₄, List.mem_append, mem_toList, mem_sdiff, mem_univ, true_and]
    tauto
  have hnd : L.Nodup := by
    have s₁ : ∀ x, x ∈ P₁ → x ∈ P₂ := fun x hx => h₁₂ hx
    have s₂ : ∀ x, x ∈ P₂ → x ∈ P₃ := fun x hx => h₂₃ hx
    simp only [hL, L₁, L₂, L₃, L₄, List.nodup_append, nodup_toList, mem_toList, mem_sdiff,
      mem_univ, true_and, List.mem_append]
    aesop
  have hlen : L.length = Fintype.card Player := by
    rw [← List.toFinset_card_of_nodup hnd, ← card_univ]
    congr 1
    ext x
    simp [hmem x]
  let e : Fin (Fintype.card Player) ≃ Player :=
    (finCongr hlen.symm).trans (List.Nodup.getEquivOfForallMemList L hnd hmem)
  have key : ∀ k, orderPrefix e k = (L.take k).toFinset := by
    intro k
    ext j
    rw [mem_orderPrefix, List.mem_toFinset, List.mem_take_iff_idxOf_lt (hmem j)]
    simp [e]
  have c₂ : P₂.card = L₁.length + L₂.length := by
    simp only [L₁, L₂, length_toList]
    rw [card_sdiff_of_subset h₁₂]
    have := card_le_card h₁₂
    omega
  have c₃ : P₃.card = L₁.length + L₂.length + L₃.length := by
    rw [← c₂]
    simp only [L₃, length_toList]
    rw [card_sdiff_of_subset h₂₃]
    have := card_le_card h₂₃
    omega
  refine ⟨e, ?_, ?_, ?_⟩
  · rw [key, show P₁.card = L₁.length from (length_toList P₁).symm, hL, List.take_left,
      toList_toFinset]
  · have hL₂ : L = (L₁ ++ L₂) ++ (L₃ ++ L₄) := by simp [hL]
    rw [key, c₂, hL₂, List.take_left' (by simp), List.toFinset_append, toList_toFinset,
      toList_toFinset, union_sdiff_of_subset h₁₂]
  · have hL₃ : L = (L₁ ++ L₂ ++ L₃) ++ L₄ := by simp [hL]
    rw [key, c₃, hL₃, List.take_left' (by simp [add_assoc]), List.toFinset_append,
      List.toFinset_append, toList_toFinset, toList_toFinset, toList_toFinset,
      union_sdiff_of_subset h₁₂, union_sdiff_of_subset h₂₃]

/-- **Games whose marginal vectors are core allocations are convex.** Let $v$ be a cooperative
game on a finite set $N$ of players, so that $v(\emptyset) = 0$. For an order of arrival $e$,
the marginal vector of $e$ gives each player $i$ the amount $v(P_i \cup \{i\}) - v(P_i)$,
where $P_i$ is the set of players who arrive before $i$. If, for every order of arrival $e$, the
marginal vector of $e$ is a core allocation of $v$ (its entries add up to $v(N)$, and those of
the players of each coalition $S$ to at least $v(S)$), then $v$ is convex:
$v(S) + v(T) \le v(S \cup T) + v(S \cap T)$ for all coalitions $S, T \subseteq N$.

Source: Derived here from the repository page [A game whose marginal vectors are all core
allocations is convex](https://github.com/facebookresearch/atlas-lean/blob/0400680878d0e6a9dc821c54d24b46cc51be8085/graph/roadmap/GameTheory/cooperative-games/shapley-value/convex-of-marginal-vectors-in-core.md). -/
public theorem isConvex_of_forall_isCoreAllocation_marginalVector {v : CoopGame Player}
    (hcore : ∀ e : Fin (Fintype.card Player) ≃ Player, IsCoreAllocation v (marginalVector v e)) :
    v.IsConvex := by
  classical
  intro S T
  obtain ⟨e, h₁, h₂, h₃⟩ := exists_orderPrefix_eq_of_subset (S ∩ T).toFinset T.toFinset
    (S ∪ T).toFinset (Set.toFinset_subset_toFinset.mpr Set.inter_subset_right)
    (Set.toFinset_subset_toFinset.mpr Set.subset_union_right)
  have hsum : ∀ P : Finset Player, orderPrefix e P.card = P →
      ∑ i ∈ P, marginalVector v e i = v.charFun ↑P := by
    intro P hP
    have h := sum_marginalVector_orderPrefix v e (card_le_univ P)
    rwa [hP] at h
  have hS := (hcore e).2 S.toFinset
  have hsplit : S.toFinset = (S ∩ T).toFinset ∪ ((S ∪ T).toFinset \ T.toFinset) := by
    ext x
    simp only [Set.mem_toFinset, mem_union, mem_sdiff, Set.mem_inter_iff, Set.mem_union]
    tauto
  have hdisj : Disjoint (S ∩ T).toFinset ((S ∪ T).toFinset \ T.toFinset) := by
    rw [disjoint_left]
    intro x hx hx'
    simp only [Set.mem_toFinset, mem_sdiff, Set.mem_inter_iff] at hx hx'
    exact hx'.2 hx.2
  rw [hsplit, sum_union hdisj,
    sum_sdiff_eq_sub (Set.toFinset_subset_toFinset.mpr Set.subset_union_right),
    hsum _ h₁, hsum _ h₂, hsum _ h₃, ← hsplit] at hS
  simp only [Set.coe_toFinset] at hS
  linarith

end CoopGame

end MathlibExt.GameTheory.ShapleyValue

open MathlibExt.GameTheory.ShapleyValue
open MathlibExt.GameTheory.BondarevaShapleyWanted

namespace MathlibExt.GameTheory.MarginalVectorsCoreConvexWanted

-- `[Nonempty Player]` stays from the page's statement; the proof is
-- `CoopGame.isConvex_of_forall_isCoreAllocation_marginalVector`, which does not need it. The
-- statement's `[DecidableEq Player]` is used only by that proof, not by the statement itself.
set_option linter.unusedDecidableInType false in
/-- A normalized transferable-utility game on a finite nonempty player set is convex if
the marginal vector of every arrival order is a core allocation. An arrival order `σ`
enumerates the players by `Fin (Fintype.card Player)`; the predecessors of `i` are the players
`j` with `σ.symm j < σ.symm i`. Normalization is bundled in `CoopGame.empty`. Convexity means
supermodularity of the characteristic function on all coalitions.

Source: Hans Peters, *Game Theory: A Multi-Leveled Approach*, second edition, Springer (2015),
chapter 18, §18.2, Definition 18.4 and the proof of Theorem 18.6(b), pp. 329–331,
https://doi.org/10.1007/978-3-662-46950-7_18. -/
@[nolint unusedArguments]
theorem convex_of_marginal_vectors_mem_core
    {Player : Type*} [Fintype Player] [Nonempty Player] [DecidableEq Player]
    (v : CoopGame Player)
    (hcore : ∀ σ : Fin (Fintype.card Player) ≃ Player,
      IsCoreAllocation v (fun i =>
        v.charFun (insert i {j | σ.symm j < σ.symm i}) -
          v.charFun {j | σ.symm j < σ.symm i})) :
    ∀ S T : Set Player,
      v.charFun S + v.charFun T ≤ v.charFun (S ∪ T) + v.charFun (S ∩ T) :=
  CoopGame.isConvex_of_forall_isCoreAllocation_marginalVector fun σ => by
    convert hcore σ using 2 with i
    simp [marginalVector, predecessors]

end MathlibExt.GameTheory.MarginalVectorsCoreConvexWanted

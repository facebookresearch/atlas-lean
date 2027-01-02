/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PathwidthCocomparabilityGraphsDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Correct
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Computability.Complexity.Karp.CliqueCorrect
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import MathlibExt.Combinatorics.SimpleGraph.PathwidthLayout
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# SAT reduces to PATHWIDTH OF COCOMPARABILITY GRAPHS

This module proves `satDec_polyManyOneRed_pathwidthCocomparabilityGraphs`: SAT reduces in
polynomial time to PATHWIDTH OF COCOMPARABILITY GRAPHS.
-/

-- Internal step of the reduction from CLIQUE to PATHWIDTH OF COCOMPARABILITY GRAPHS: a
-- cobipartite graph built from a CLIQUE instance on `n` vertices with target `k`, and the two
-- directions of its correctness. Each vertex, and one extra dummy vertex `n`, becomes a group of
-- `W = 2 k R` copies; each ordered pair of groups becomes `R` copies. The group copies form a
-- clique, the pair copies form a clique, and a pair copy is joined to the copies of its two
-- groups. A path decomposition passes from a bag holding every pair copy to a bag holding every
-- group copy, and a pair copy can leave only after both of its groups have arrived. Only the bag
-- at which the `(k + 1)`-st group arrives can exceed the bound `(n + 1)² R + (k² + 2 k) R`, and it
-- does unless the first `k` groups form a clique. The weights `2 k R`, `R` and `R - 1` and the
-- budget `(k² + 2 k) R` follow the cumulative-cost reduction of
-- `SequencingToMinimizeMaximumCumulativeCostHardness`, which takes `R = (n + 1)²`; here
-- `R = (n + 2)²` exceeds the number of pairs. The rest is derived here.

set_option autoImplicit false

namespace MetaMathlibExt.Complexity.NPComplete.PathwidthCocomparabilityGraphs.Internal

open Finset

-- The graph

-- `R = (n + 2)²` copies of each ordered pair of groups: more than the `(n + 1)²` pairs.
private def pairCopies (n : ℕ) : ℕ := (n + 2) * (n + 2)

-- `W = 2 k R` copies of each group.
private def groupCopies (n k : ℕ) : ℕ := 2 * k * pairCopies n

-- The bound `K`, with `K + 1 = (n + 1)² R + (k² + 2 k) R`.
private def widthBound (n k : ℕ) : ℕ :=
  (n + 1) * (n + 1) * pairCopies n + (k * k + 2 * k) * pairCopies n - 1

-- Whether an edge list joins two vertices, in either direction.
private def joins (E : List (ℕ × ℕ)) (i j : ℕ) : Bool := decide ((i, j) ∈ E ∨ (j, i) ∈ E)

-- A pair of groups is deficient when its first group is the dummy group `n`, or when it is a
-- pair of two real vertices `i < j < n` that the edge list does not join.
private def deficient (n : ℕ) (E : List (ℕ × ℕ)) (i j : ℕ) : Bool :=
  decide (i = n) || (decide (i < j) && decide (j < n) && !joins E i j)

-- The vertices: the copies `(v, c)` of the groups and the copies `((i, j), c)` of the pairs.
private abbrev Vtx (n W R : ℕ) := (Fin (n + 1) × Fin W) ⊕ ((Fin (n + 1) × Fin (n + 1)) × Fin R)

-- The first copy of a deficient pair is global: it meets every group.
private def IsGlobal (n : ℕ) (E : List (ℕ × ℕ)) {R : ℕ} (x : (Fin (n + 1) × Fin (n + 1)) × Fin R) :
    Prop :=
  deficient n E x.1.1 x.1.2 = true ∧ (x.2 : ℕ) = 0

private instance instDecidableIsGlobal (n : ℕ) (E : List (ℕ × ℕ)) {R : ℕ}
    (x : (Fin (n + 1) × Fin (n + 1)) × Fin R) : Decidable (IsGlobal n E x) :=
  inferInstanceAs (Decidable (_ ∧ _))

-- A copy of the group `v` meets a pair copy `x` when `x` is global or `v` is a group of `x`.
private def Meets (n : ℕ) (E : List (ℕ × ℕ)) {R : ℕ} (v : Fin (n + 1))
    (x : (Fin (n + 1) × Fin (n + 1)) × Fin R) : Prop :=
  IsGlobal n E x ∨ v = x.1.1 ∨ v = x.1.2

-- The graph: the group copies form a clique, the pair copies form a clique, and a group copy and
-- a pair copy are adjacent when they meet.
private def layered (n W R : ℕ) (E : List (ℕ × ℕ)) : SimpleGraph (Vtx n W R) where
  Adj
    | .inl a, .inl b => a ≠ b
    | .inr a, .inr b => a ≠ b
    | .inl a, .inr b => Meets n E a.1 b
    | .inr a, .inl b => Meets n E b.1 a
  symm := ⟨by
    rintro (a | a) (b | b) h
    · exact fun e => h e.symm
    · exact h
    · exact h
    · exact fun e => h e.symm⟩
  loopless := ⟨by
    rintro (a | a) h
    · exact h rfl
    · exact h rfl⟩

variable {n W R : ℕ} {E : List (ℕ × ℕ)}

@[simp] private theorem layered_adj_inl_inl (a b : Fin (n + 1) × Fin W) :
    (layered n W R E).Adj (.inl a) (.inl b) ↔ a ≠ b := Iff.rfl

@[simp] private theorem layered_adj_inr_inr (a b : (Fin (n + 1) × Fin (n + 1)) × Fin R) :
    (layered n W R E).Adj (.inr a) (.inr b) ↔ a ≠ b := Iff.rfl

@[simp] private theorem layered_adj_inl_inr (a : Fin (n + 1) × Fin W)
    (b : (Fin (n + 1) × Fin (n + 1)) × Fin R) :
    (layered n W R E).Adj (.inl a) (.inr b) ↔ Meets n E a.1 b := Iff.rfl

-- Counting the settled pair copies

-- The pair copies settled by a set `S` of groups: the copies of the pairs inside `S`, except
-- the global ones.
private def settled (n : ℕ) (E : List (ℕ × ℕ)) (R : ℕ) (S : Finset (Fin (n + 1))) :
    Finset ((Fin (n + 1) × Fin (n + 1)) × Fin R) :=
  univ.filter fun x => ¬ IsGlobal n E x ∧ x.1.1 ∈ S ∧ x.1.2 ∈ S

-- The number of deficient pairs inside `S`.
private def deficit (n : ℕ) (E : List (ℕ × ℕ)) (S : Finset (Fin (n + 1))) : ℕ :=
  ((S ×ˢ S).filter fun p => deficient n E p.1 p.2 = true).card

-- The pairs inside `S` have `|S|² R` copies: the settled ones and one global copy for each
-- deficient pair.
private theorem card_settled_add (hR : 0 < R) (S : Finset (Fin (n + 1))) :
    (settled n E R S).card + deficit n E S = S.card * S.card * R := by
  classical
  have hsplit := card_filter_add_card_filter_not (s := (S ×ˢ S) ×ˢ (univ : Finset (Fin R)))
    (fun x => ¬ IsGlobal n E x)
  have h₁ : ((S ×ˢ S) ×ˢ (univ : Finset (Fin R))).filter (fun x => ¬ IsGlobal n E x) =
      settled n E R S := by
    ext x
    simp only [settled, mem_filter, mem_product, mem_univ, and_true, true_and]
    tauto
  have h₂ : (((S ×ˢ S) ×ˢ (univ : Finset (Fin R))).filter
      fun x => ¬ ¬ IsGlobal n E x).card = deficit n E S := by
    refine card_bij (fun x _ => x.1) ?_ ?_ ?_
    · intro x hx
      simp only [mem_filter, mem_product, not_not, IsGlobal] at hx
      exact mem_filter.mpr ⟨mem_product.mpr hx.1.1, hx.2.1⟩
    · intro x hx y hy hxy
      simp only [mem_filter, not_not, IsGlobal] at hx hy
      exact Prod.ext hxy (Fin.ext (hx.2.2.trans hy.2.2.symm))
    · intro p hp
      obtain ⟨hp, hd⟩ := mem_filter.mp hp
      exact ⟨(p, ⟨0, hR⟩), mem_filter.mpr ⟨mem_product.mpr ⟨hp, mem_univ _⟩,
        not_not.mpr ⟨hd, rfl⟩⟩, rfl⟩
  rw [h₁, h₂, card_product, card_product, card_univ, Fintype.card_fin] at hsplit
  exact hsplit

private theorem deficit_le (S : Finset (Fin (n + 1))) : deficit n E S ≤ S.card * S.card :=
  (card_filter_le _ _).trans (card_product S S).le

-- Completeness: a clique gives a path decomposition

-- An ordering of the groups that lists the members of `Q` first.
private theorem exists_rank (Q : Finset (Fin (n + 1))) :
    ∃ ρ : Fin (n + 1) ≃ Fin (n + 1), ∀ v, (ρ v : ℕ) < Q.card ↔ v ∈ Q := by
  classical
  have hle : Q.card ≤ n + 1 := by simpa using card_le_univ Q
  have hc : (Qᶜ).card = n + 1 - Q.card := by rw [card_compl, Fintype.card_fin]
  let e₁ : {v // v ∈ Q} ≃ Fin Q.card := Q.equivFinOfCardEq rfl
  let e₂ : {v // v ∉ Q} ≃ Fin (n + 1 - Q.card) :=
    (Equiv.subtypeEquivRight fun v => (mem_compl (s := Q) (a := v)).symm).trans
      (Qᶜ.equivFinOfCardEq hc)
  let ρ : Fin (n + 1) ≃ Fin (n + 1) := (Equiv.sumCompl (· ∈ Q)).symm.trans
    ((e₁.sumCongr e₂).trans (finSumFinEquiv.trans (finCongr (by omega))))
  refine ⟨ρ, fun v => ?_⟩
  by_cases hv : v ∈ Q
  · simp only [ρ, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hv, Equiv.sumCongr_apply,
      Sum.map_inl, finSumFinEquiv_apply_left, finCongr_apply, Fin.val_cast, Fin.val_castAdd]
    exact iff_of_true (Fin.isLt _) hv
  · simp only [ρ, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_neg hv, Equiv.sumCongr_apply,
      Sum.map_inr, finSumFinEquiv_apply_right, finCongr_apply, Fin.val_cast, Fin.val_natAdd]
    exact iff_of_false (by omega) hv

-- The bag at step `t` of the ordering `ρ`: the copies of the first `t` groups, and the pair
-- copies that are global or have a group beyond the first `t - 1`.
private def sweep (n : ℕ) (E : List (ℕ × ℕ)) (W R : ℕ) (ρ : Fin (n + 1) ≃ Fin (n + 1)) (t : ℕ) :
    Finset (Vtx n W R) :=
  ((univ.filter fun v : Fin (n + 1) => (ρ v : ℕ) < t) ×ˢ (univ : Finset (Fin W))).disjSum
    (univ.filter fun x : (Fin (n + 1) × Fin (n + 1)) × Fin R =>
      IsGlobal n E x ∨ t ≤ (ρ x.1.1 : ℕ) + 1 ∨ t ≤ (ρ x.1.2 : ℕ) + 1)

private theorem sweep_isPathDecomposition (ρ : Fin (n + 1) ≃ Fin (n + 1)) :
    (layered n W R E).IsPathDecomposition fun t : Fin (n + 2) => sweep n E W R ρ t := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (y | x)
    · exact ⟨Fin.last _, by simp [sweep, Nat.le_of_lt_succ (ρ y.1).isLt]⟩
    · exact ⟨0, by simp [sweep]⟩
  · rintro (a | a) (b | b) h
    · exact ⟨Fin.last _, by simp [sweep, Nat.le_of_lt_succ (ρ a.1).isLt],
        by simp [sweep, Nat.le_of_lt_succ (ρ b.1).isLt]⟩
    · refine ⟨⟨ρ a.1 + 1, by omega⟩, by simp [sweep], ?_⟩
      simp only [sweep, inr_mem_disjSum, mem_filter, mem_univ, true_and]
      rcases h with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (by rw [h]))
      · exact Or.inr (Or.inr (by rw [h]))
    · refine ⟨⟨ρ b.1 + 1, by omega⟩, ?_, by simp [sweep]⟩
      simp only [sweep, inr_mem_disjSum, mem_filter, mem_univ, true_and]
      rcases h with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (by rw [h]))
      · exact Or.inr (Or.inr (by rw [h]))
    · exact ⟨0, by simp [sweep], by simp [sweep]⟩
  · rintro (y | x) t₁ t₂ t₃ h₁₂ h₂₃ h₁ h₃
    · simp only [sweep, inl_mem_disjSum, mem_product, mem_filter, mem_univ, true_and,
        and_true] at h₁ ⊢
      exact lt_of_lt_of_le h₁ (Fin.le_def.mp h₁₂)
    · simp only [sweep, inr_mem_disjSum, mem_filter, mem_univ, true_and] at h₃ ⊢
      have h := Fin.le_def.mp h₂₃
      rcases h₃ with h₃ | h₃ | h₃
      · exact Or.inl h₃
      · exact Or.inr (Or.inl (h.trans h₃))
      · exact Or.inr (Or.inr (h.trans h₃))

private theorem card_sweep_add (ρ : Fin (n + 1) ≃ Fin (n + 1)) {t : ℕ} (ht : t ≤ n + 1) :
    (sweep n E W R ρ t).card + (settled n E R (univ.filter fun v => (ρ v : ℕ) + 1 < t)).card =
      t * W + (n + 1) * (n + 1) * R := by
  classical
  set S := univ.filter fun v : Fin (n + 1) => (ρ v : ℕ) + 1 < t with hSdef
  -- The first `t` places of `ρ` hold `t` groups.
  have hY : (univ.filter fun v : Fin (n + 1) => (ρ v : ℕ) < t).card = t := by
    have h : (univ.filter fun v : Fin (n + 1) => (ρ v : ℕ) < t).card =
        (univ.filter fun i : Fin (n + 1) => (i : ℕ) < t).card :=
      card_bij (fun v _ => ρ v) (fun v hv => by simpa using hv)
        (fun a _ b _ h => ρ.injective h) fun i hi => ⟨ρ.symm i, by simpa using hi, by simp⟩
    rw [h, Fin.card_filter_val_lt]
    omega
  have hX : (univ.filter fun x : (Fin (n + 1) × Fin (n + 1)) × Fin R =>
      IsGlobal n E x ∨ t ≤ (ρ x.1.1 : ℕ) + 1 ∨ t ≤ (ρ x.1.2 : ℕ) + 1) =
      univ \ settled n E R S := by
    ext x
    simp only [settled, S, mem_sdiff, mem_filter, mem_univ, true_and]
    constructor
    · rintro (h | h | h) ⟨hg, h₁, h₂⟩
      · exact hg h
      · omega
      · omega
    · intro h
      by_cases hg : IsGlobal n E x
      · exact Or.inl hg
      · by_cases h₁ : (ρ x.1.1 : ℕ) + 1 < t
        · exact Or.inr (Or.inr (by by_contra h₂; exact h ⟨hg, h₁, by omega⟩))
        · exact Or.inr (Or.inl (by omega))
  have hsub : settled n E R S ⊆ univ := subset_univ _
  have hdiff := card_sdiff_add_card_eq_card hsub
  have hall : (univ : Finset ((Fin (n + 1) × Fin (n + 1)) × Fin R)).card =
      (n + 1) * (n + 1) * R := by
    rw [card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  rw [sweep, card_disjSum, card_product, hY, card_univ, Fintype.card_fin, hX, add_assoc, hdiff,
    hall]

private theorem widthBound_add_one (n k : ℕ) :
    widthBound n k + 1 = (n + 1) * (n + 1) * pairCopies n + (k * k + 2 * k) * pairCopies n := by
  have : 0 < (n + 1) * (n + 1) * pairCopies n :=
    Nat.mul_pos (by positivity) (by rw [pairCopies]; positivity)
  rw [widthBound]
  omega

-- Only the step at which the `(k + 1)`-st group arrives can reach the bound, and there the first
-- `k` groups are those of the clique `Q`.
private theorem card_sweep_le {k : ℕ} (hk : k ≤ n) {Q : Finset (Fin (n + 1))}
    {ρ : Fin (n + 1) ≃ Fin (n + 1)} (hρ : ∀ v, (ρ v : ℕ) < k ↔ v ∈ Q)
    (hQ : deficit n E Q = 0) {t : ℕ} (ht : t ≤ n + 1) :
    (sweep n E (groupCopies n k) (pairCopies n) ρ t).card ≤ widthBound n k + 1 := by
  classical
  have hR : (n + 1) * (n + 1) < pairCopies n := by rw [pairCopies]; nlinarith
  rw [widthBound_add_one]
  have hadd := card_sweep_add (E := E) (W := groupCopies n k) (R := pairCopies n) ρ ht
  rw [groupCopies] at hadd ⊢
  rcases Nat.eq_zero_or_pos t with rfl | ht1
  · omega
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  have hS : (univ.filter fun v : Fin (n + 1) => (ρ v : ℕ) + 1 < s + 1) =
      univ.filter fun v => (ρ v : ℕ) < s := by
    ext v
    simp only [mem_filter, mem_univ, true_and]
    omega
  rw [hS] at hadd
  have hs : (univ.filter fun v : Fin (n + 1) => (ρ v : ℕ) < s).card = s := by
    have h : (univ.filter fun v : Fin (n + 1) => (ρ v : ℕ) < s).card =
        (univ.filter fun i : Fin (n + 1) => (i : ℕ) < s).card :=
      card_bij (fun v _ => ρ v) (fun v hv => by simpa using hv)
        (fun a _ b _ h => ρ.injective h) fun i hi => ⟨ρ.symm i, by simpa using hi, by simp⟩
    rw [h, Fin.card_filter_val_lt]
    omega
  have hset := card_settled_add (E := E) (by omega : 0 < pairCopies n)
    (univ.filter fun v : Fin (n + 1) => (ρ v : ℕ) < s)
  rw [hs] at hset
  have key : (s + 1) * (2 * k * pairCopies n) +
      deficit n E (univ.filter fun v : Fin (n + 1) => (ρ v : ℕ) < s) ≤
      (k * k + 2 * k) * pairCopies n + s * s * pairCopies n := by
    by_cases hsk : s = k
    · subst hsk
      have hSQ : (univ.filter fun v : Fin (n + 1) => (ρ v : ℕ) < s) = Q := by
        ext v
        simp only [mem_filter, mem_univ, true_and, hρ v]
      rw [hSQ, hQ, add_zero]
      exact le_of_eq (by ring)
    · have hd := deficit_le (E := E) (univ.filter fun v : Fin (n + 1) => (ρ v : ℕ) < s)
      rw [hs] at hd
      have hsn : s * s ≤ (n + 1) * (n + 1) := Nat.mul_le_mul (by omega) (by omega)
      -- `2 k (s + 1) + 1 ≤ k² + 2 k + s²`, as `s ≠ k`.
      have hsq : 2 * k * (s + 1) + 1 ≤ k * k + 2 * k + s * s := by
        rcases Nat.lt_or_gt_of_ne hsk with h | h
        · obtain ⟨a, rfl⟩ : ∃ a, k = s + a + 1 := ⟨k - s - 1, by omega⟩
          nlinarith [Nat.zero_le (a * a)]
        · obtain ⟨a, rfl⟩ : ∃ a, s = k + a + 1 := ⟨s - k - 1, by omega⟩
          nlinarith [Nat.zero_le (a * a)]
      have h2 := Nat.mul_le_mul_right (pairCopies n) hsq
      have h3 : (s + 1) * (2 * k * pairCopies n) + pairCopies n =
          (2 * k * (s + 1) + 1) * pairCopies n := by ring
      have h4 : (k * k + 2 * k + s * s) * pairCopies n =
          (k * k + 2 * k) * pairCopies n + s * s * pairCopies n := by ring
      omega
  omega

private theorem hasPathwidthAtMost_of_clique {k : ℕ} (hk : k ≤ n) (Q : Finset (Fin (n + 1)))
    (hcard : Q.card = k) (hQ : deficit n E Q = 0) :
    (layered n (groupCopies n k) (pairCopies n) E).HasPathwidthAtMost (widthBound n k) := by
  obtain ⟨ρ, hρ⟩ := exists_rank Q
  rw [hcard] at hρ
  exact ⟨n + 2, fun t => sweep n E _ _ ρ t, sweep_isPathDecomposition ρ,
    fun t => card_sweep_le hk hρ hQ (by omega)⟩

-- Soundness: a small path decomposition gives a clique

section Interval

variable {V : Type*} {G : SimpleGraph V} {r : ℕ} {B : Fin r → Finset V}

-- The first and the last bag containing a vertex.
private def start [DecidableEq V] (hB : G.IsPathDecomposition B) (u : V) : Fin r :=
  (univ.filter fun t => u ∈ B t).min' (let ⟨t, ht⟩ := hB.1 u; ⟨t, mem_filter.mpr ⟨mem_univ _, ht⟩⟩)

private def stop [DecidableEq V] (hB : G.IsPathDecomposition B) (u : V) : Fin r :=
  (univ.filter fun t => u ∈ B t).max' (let ⟨t, ht⟩ := hB.1 u; ⟨t, mem_filter.mpr ⟨mem_univ _, ht⟩⟩)

private theorem mem_start [DecidableEq V] (hB : G.IsPathDecomposition B) (u : V) :
    u ∈ B (start hB u) := by
  unfold start
  exact (mem_filter.mp (min'_mem (univ.filter fun t : Fin r => u ∈ B t) _)).2

private theorem start_le [DecidableEq V] (hB : G.IsPathDecomposition B) {u : V} {t : Fin r}
    (h : u ∈ B t) : start hB u ≤ t := by
  unfold start
  exact min'_le (univ.filter fun t' : Fin r => u ∈ B t') t (mem_filter.mpr ⟨mem_univ t, h⟩)

private theorem mem_stop [DecidableEq V] (hB : G.IsPathDecomposition B) (u : V) :
    u ∈ B (stop hB u) := by
  unfold stop
  exact (mem_filter.mp (max'_mem (univ.filter fun t : Fin r => u ∈ B t) _)).2

private theorem le_stop [DecidableEq V] (hB : G.IsPathDecomposition B) {u : V} {t : Fin r}
    (h : u ∈ B t) : t ≤ stop hB u := by
  unfold stop
  exact le_max' (univ.filter fun t' : Fin r => u ∈ B t') t (mem_filter.mpr ⟨mem_univ t, h⟩)

-- Pairwise adjacent vertices share a bag: the first bag of the vertex that enters last.
private theorem exists_common_bag (hB : G.IsPathDecomposition B) {C : Finset V} (hne : C.Nonempty)
    (hC : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → G.Adj u v) : ∃ t, ∀ u ∈ C, u ∈ B t := by
  classical
  obtain ⟨w, hw, hlast⟩ := exists_max_image C (start hB) hne
  refine ⟨start hB w, fun u hu => ?_⟩
  by_cases huw : u = w
  · rw [huw]
    exact mem_start hB w
  · obtain ⟨s, hus, hws⟩ := hB.2.1 u w (hC u hu w hw huw)
    exact hB.2.2 u _ _ _ (hlast u hu) (start_le hB hws) (mem_start hB u) hus

-- The bags in reverse order form a path decomposition too.
private theorem isPathDecomposition_rev (hB : G.IsPathDecomposition B) :
    G.IsPathDecomposition fun t => B t.rev := by
  refine ⟨fun v => ?_, fun u v h => ?_, fun v a b c hab hbc ha hc => ?_⟩
  · obtain ⟨t, ht⟩ := hB.1 v
    exact ⟨t.rev, by simpa using ht⟩
  · obtain ⟨t, hu, hv⟩ := hB.2.1 u v h
    exact ⟨t.rev, by simpa using hu, by simpa using hv⟩
  · exact hB.2.2 v c.rev b.rev a.rev (Fin.rev_le_rev.mpr hbc) (Fin.rev_le_rev.mpr hab) hc ha

end Interval

-- If the pair copies share the bag `p` and the group copies share a later bag `q`, then the
-- bag at which the `(k + 1)`-st group has fully arrived holds the copies of `k + 1` groups and
-- every pair copy except those settled by the groups that arrived before; within the bound, those
-- earlier groups are `k` groups with no deficient pair.
private theorem deficit_eq_zero_of_bags {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {r : ℕ}
    {B : Fin r → Finset (Vtx n (groupCopies n k) (pairCopies n))}
    (hB : (layered n (groupCopies n k) (pairCopies n) E).IsPathDecomposition B)
    (hsize : ∀ t, (B t).card ≤ widthBound n k + 1) {p q : Fin r} (hpq : p ≤ q)
    (hp : ∀ x, (Sum.inr x : Vtx n (groupCopies n k) (pairCopies n)) ∈ B p)
    (hq : ∀ y, (Sum.inl y : Vtx n (groupCopies n k) (pairCopies n)) ∈ B q) :
    ∃ T : Finset (Fin (n + 1)), T.card = k ∧ deficit n E T = 0 := by
  classical
  have hR : 0 < pairCopies n := by rw [pairCopies]; positivity
  have hW : 0 < groupCopies n k := Nat.mul_pos (Nat.mul_pos two_pos hk) hR
  -- The arrival of a group: the last first bag of its copies, and at least `p`.
  let a : Fin (n + 1) → ℕ := fun v =>
    (univ : Finset (Fin (groupCopies n k))).sup fun c => max (start hB (Sum.inl (v, c)) : ℕ) p
  have ha (v : Fin (n + 1)) (c : Fin (groupCopies n k)) :
      (start hB (Sum.inl (v, c)) : ℕ) ≤ a v :=
    (le_max_left _ _).trans
      (le_sup (f := fun c => max (start hB (Sum.inl (v, c)) : ℕ) p) (mem_univ c))
  have hpa (v : Fin (n + 1)) : (p : ℕ) ≤ a v :=
    (le_max_right _ _).trans
      (le_sup (f := fun c => max (start hB (Sum.inl (v, c)) : ℕ) p) (mem_univ ⟨0, hW⟩))
  have haq (v : Fin (n + 1)) : a v ≤ q :=
    Finset.sup_le fun c _ => max_le (Fin.le_def.mp (start_le hB (hq (v, c)))) (Fin.le_def.mp hpq)
  have hall : (univ.filter fun v => a v ≤ q).card = n + 1 := by
    rw [filter_true_of_mem fun v _ => haq v, card_univ, Fintype.card_fin]
  have hex : ∃ t, k + 1 ≤ (univ.filter fun v => a v ≤ t).card := ⟨q, by omega⟩
  have hU : k + 1 ≤ (univ.filter fun v => a v ≤ Nat.find hex).card := Nat.find_spec hex
  have hτq : Nat.find hex ≤ q := Nat.find_min' hex (by omega)
  have hpτ : (p : ℕ) ≤ Nat.find hex := by
    by_contra h
    have hempty : (univ.filter fun v => a v ≤ Nat.find hex) = ∅ :=
      filter_eq_empty_iff.mpr fun v _ => by have := hpa v; omega
    rw [hempty, card_empty] at hU
    omega
  have hT : (univ.filter fun v => a v < Nat.find hex).card ≤ k := by
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
    · rw [h0]
      simp
    · have hmin := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
      have heq : (univ.filter fun v => a v < Nat.find hex) =
          univ.filter fun v => a v ≤ Nat.find hex - 1 := by
        ext v
        simp only [mem_filter, mem_univ, true_and]
        omega
      rw [heq]
      omega
  set τ := Nat.find hex
  set T := univ.filter fun v => a v < τ
  set U := univ.filter fun v => a v ≤ τ
  let t₀ : Fin r := ⟨τ, lt_of_le_of_lt hτq q.isLt⟩
  have hsub : (U ×ˢ (univ : Finset (Fin (groupCopies n k)))).disjSum
      (univ \ settled n E (pairCopies n) T) ⊆ B t₀ := by
    rintro (⟨v, c⟩ | x) h
    · rw [inl_mem_disjSum, mem_product] at h
      have hv : a v ≤ τ := (mem_filter.mp h.1).2
      exact hB.2.2 _ _ t₀ q (Fin.le_def.mpr ((ha v c).trans hv)) (Fin.le_def.mpr hτq)
        (mem_start hB _) (hq _)
    · rw [inr_mem_disjSum, mem_sdiff] at h
      by_contra hx
      have hstop : (stop hB (Sum.inr x) : ℕ) < τ := by
        by_contra hle
        exact hx (hB.2.2 _ p t₀ _ (Fin.le_def.mpr hpτ) (Fin.le_def.mpr (Nat.le_of_not_lt hle))
          (hp x) (mem_stop hB _))
      -- A group whose copies all meet `x` arrives before `x` leaves.
      have early (v : Fin (n + 1)) (hv : Meets n E v x) : v ∈ T := by
        refine mem_filter.mpr ⟨mem_univ _,
          lt_of_le_of_lt (Finset.sup_le fun c _ => max_le ?_ ?_) hstop⟩
        · obtain ⟨s, hs₁, hs₂⟩ := hB.2.1 (Sum.inl (v, c)) (Sum.inr x) hv
          exact Fin.le_def.mp ((start_le hB hs₁).trans (le_stop hB hs₂))
        · exact Fin.le_def.mp (le_stop hB (hp x))
      by_cases hg : IsGlobal n E x
      · have hTu : T = univ := eq_univ_of_forall fun v => early v (Or.inl hg)
        rw [hTu, card_univ, Fintype.card_fin] at hT
        omega
      · exact h.2 (mem_filter.mpr ⟨mem_univ _, hg, early _ (Or.inr (Or.inl rfl)),
          early _ (Or.inr (Or.inr rfl))⟩)
  have hcard := (card_le_card hsub).trans (hsize t₀)
  have hdiff := card_sdiff_add_card_eq_card (subset_univ (settled n E (pairCopies n) T))
  rw [card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hdiff
  rw [card_disjSum, card_product, card_univ, Fintype.card_fin, widthBound_add_one] at hcard
  have hset := card_settled_add (E := E) hR T
  have h₁ : (k + 1) * groupCopies n k ≤ U.card * groupCopies n k := Nat.mul_le_mul_right _ hU
  have h₂ : (k + 1) * groupCopies n k =
      (k * k + 2 * k) * pairCopies n + k * k * pairCopies n := by
    rw [groupCopies]
    ring
  have h₃ : T.card * T.card * pairCopies n ≤ k * k * pairCopies n :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul hT hT)
  have hd0 : deficit n E T = 0 := by omega
  have hss : T.card * T.card * pairCopies n = k * k * pairCopies n := by omega
  exact ⟨T, Nat.mul_self_inj.mp (Nat.eq_of_mul_eq_mul_right hR hss), hd0⟩

private theorem exists_deficit_eq_zero {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (h : (layered n (groupCopies n k) (pairCopies n) E).HasPathwidthAtMost (widthBound n k)) :
    ∃ T : Finset (Fin (n + 1)), T.card = k ∧ deficit n E T = 0 := by
  classical
  obtain ⟨r, B, hB, hsize⟩ := h
  have hR : 0 < pairCopies n := by rw [pairCopies]; positivity
  have hW : 0 < groupCopies n k := Nat.mul_pos (Nat.mul_pos two_pos hk) hR
  obtain ⟨p, hp⟩ := exists_common_bag hB (C := univ.map Function.Embedding.inr)
    ⟨Sum.inr ((0, 0), ⟨0, hR⟩), mem_map_of_mem _ (mem_univ _)⟩ (by
      intro u hu v hv huv
      obtain ⟨x, -, rfl⟩ := mem_map.mp hu
      obtain ⟨y, -, rfl⟩ := mem_map.mp hv
      exact (layered_adj_inr_inr x y).mpr fun e => huv (by rw [e]))
  obtain ⟨q, hq⟩ := exists_common_bag hB (C := univ.map Function.Embedding.inl)
    ⟨Sum.inl (0, ⟨0, hW⟩), mem_map_of_mem _ (mem_univ _)⟩ (by
      intro u hu v hv huv
      obtain ⟨x, -, rfl⟩ := mem_map.mp hu
      obtain ⟨y, -, rfl⟩ := mem_map.mp hv
      exact (layered_adj_inl_inl x y).mpr fun e => huv (by rw [e]))
  have hp' (x : (Fin (n + 1) × Fin (n + 1)) × Fin (pairCopies n)) :
      (Sum.inr x : Vtx n (groupCopies n k) (pairCopies n)) ∈ B p :=
    hp _ (mem_map_of_mem _ (mem_univ x))
  have hq' (y : Fin (n + 1) × Fin (groupCopies n k)) :
      (Sum.inl y : Vtx n (groupCopies n k) (pairCopies n)) ∈ B q :=
    hq _ (mem_map_of_mem _ (mem_univ y))
  rcases le_total p q with hpq | hqp
  · exact deficit_eq_zero_of_bags hk hkn hB hsize hpq hp' hq'
  · exact deficit_eq_zero_of_bags hk hkn (isPathDecomposition_rev hB) (fun t => hsize t.rev)
      (Fin.rev_le_rev.mpr hqp) (by simpa using hp') (by simpa using hq')

end MetaMathlibExt.Complexity.NPComplete.PathwidthCocomparabilityGraphs.Internal

-- Internal step of the reduction from CLIQUE to PATHWIDTH OF COCOMPARABILITY GRAPHS: the graph
-- above as an instance on the vertices `0, …, N - 1`, with the group copies first; its
-- well-formedness; and the correctness of the map on bit strings.

set_option autoImplicit false

namespace MetaMathlibExt.Complexity.NPComplete.PathwidthCocomparabilityGraphs.Internal

open Finset MetaMathlibExt BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.PathwidthChordalGraphs
open Cslib.Complexity.Karp Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect

-- The instance

-- The group copies are the vertices below `groupVertices n k`; the pair copies follow.
private def groupVertices (n k : ℕ) : ℕ := (n + 1) * groupCopies n k

private def numVertices (n k : ℕ) : ℕ := groupVertices n k + (n + 1) * (n + 1) * pairCopies n

-- Whether the group copy `a` meets the pair copy at offset `x` past the group copies: `a` is a
-- copy of the group `a / W`, and `x` is copy `x % R` of the pair `(i, j)` with
-- `x / R = (n + 1) i + j`.
private def crossNum (n k : ℕ) (E : List (ℕ × ℕ)) (a x : ℕ) : Bool :=
  (deficient n E (x / pairCopies n / (n + 1)) (x / pairCopies n % (n + 1)) &&
      decide (x % pairCopies n = 0)) ||
    decide (a / groupCopies n k = x / pairCopies n / (n + 1)) ||
    decide (a / groupCopies n k = x / pairCopies n % (n + 1))

-- Whether the vertices `a < b` are adjacent.
private def adjNum (n k : ℕ) (E : List (ℕ × ℕ)) (a b : ℕ) : Bool :=
  if b < groupVertices n k then true
  else if groupVertices n k ≤ a then true
  else crossNum n k E a (b - groupVertices n k)

private def edgeList (n k : ℕ) (E : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (List.range (numVertices n k)).flatMap fun b =>
    (List.range b).flatMap fun a => if adjNum n k E a b then [(a, b)] else []

private def instanceOf (n k : ℕ) (E : List (ℕ × ℕ)) : PathwidthChordalGraphsInstance :=
  (numVertices n k, edgeList n k E, widthBound n k)

variable {n k : ℕ} {E : List (ℕ × ℕ)}

private theorem mem_edgeList {a b : ℕ} :
    (a, b) ∈ edgeList n k E ↔ a < b ∧ b < numVertices n k ∧ adjNum n k E a b = true := by
  simp only [edgeList, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨b', hb', a', ha', h⟩
    split_ifs at h with hadj
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
      exact ⟨ha', hb', hadj⟩
    · simp at h
  · rintro ⟨hab, hb, hadj⟩
    exact ⟨b, hb, a, hab, by simp [hadj]⟩

-- The numbering of the vertices

-- Copy `c` of the group `v` is `c + W v`; copy `c` of the pair `(i, j)` is
-- `(n + 1) W + c + R (j + (n + 1) i)`.
private def vtxEquiv (n k : ℕ) : Vtx n (groupCopies n k) (pairCopies n) ≃ Fin (numVertices n k) :=
  (Equiv.sumCongr finProdFinEquiv
    ((Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans finProdFinEquiv)).trans
    finSumFinEquiv

private theorem vtxEquiv_inl (y : Fin (n + 1) × Fin (groupCopies n k)) :
    (vtxEquiv n k (.inl y) : ℕ) = y.2 + groupCopies n k * y.1 :=
  rfl

private theorem vtxEquiv_inr (x : (Fin (n + 1) × Fin (n + 1)) × Fin (pairCopies n)) :
    (vtxEquiv n k (.inr x) : ℕ) =
      groupVertices n k + (x.2 + pairCopies n * (x.1.2 + (n + 1) * x.1.1)) :=
  rfl

private theorem vtxEquiv_inl_lt (y : Fin (n + 1) × Fin (groupCopies n k)) :
    (vtxEquiv n k (.inl y) : ℕ) < groupVertices n k := by
  rw [vtxEquiv_inl, groupVertices]
  have h1 := y.1.isLt
  have h2 := y.2.isLt
  nlinarith

private theorem crossNum_iff (y : Fin (n + 1) × Fin (groupCopies n k))
    (x : (Fin (n + 1) × Fin (n + 1)) × Fin (pairCopies n)) :
    crossNum n k E (vtxEquiv n k (.inl y)) (vtxEquiv n k (.inr x) - groupVertices n k) = true ↔
      Meets n E y.1 x := by
  have hW : 0 < groupCopies n k := lt_of_le_of_lt (Nat.zero_le _) y.2.isLt
  have hR : 0 < pairCopies n := lt_of_le_of_lt (Nat.zero_le _) x.2.isLt
  have hpair : (x.2 + pairCopies n * (x.1.2 + (n + 1) * x.1.1)) / pairCopies n =
      x.1.2 + (n + 1) * x.1.1 := by
    rw [Nat.add_mul_div_left _ _ hR, Nat.div_eq_of_lt x.2.isLt, zero_add]
  have hcopy : (x.2 + pairCopies n * (x.1.2 + (n + 1) * x.1.1)) % pairCopies n = x.2 := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt x.2.isLt]
  have hi : (x.1.2 + (n + 1) * x.1.1) / (n + 1) = x.1.1 := by
    rw [Nat.add_mul_div_left _ _ (Nat.succ_pos n), Nat.div_eq_of_lt x.1.2.isLt, zero_add]
  have hj : (x.1.2 + (n + 1) * x.1.1) % (n + 1) = x.1.2 := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt x.1.2.isLt]
  have hv : (y.2 + groupCopies n k * y.1) / groupCopies n k = y.1 := by
    rw [Nat.add_mul_div_left _ _ hW, Nat.div_eq_of_lt y.2.isLt, zero_add]
  rw [vtxEquiv_inl, vtxEquiv_inr, Nat.add_sub_cancel_left, crossNum, hpair, hcopy, hi, hj, hv]
  simp only [Meets, IsGlobal, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Fin.ext_iff,
    or_assoc]

private theorem adjNum_iff {u w : Vtx n (groupCopies n k) (pairCopies n)}
    (h : (vtxEquiv n k u : ℕ) < vtxEquiv n k w) :
    adjNum n k E (vtxEquiv n k u) (vtxEquiv n k w) = true ↔
      (layered n (groupCopies n k) (pairCopies n) E).Adj u w := by
  have hne : u ≠ w := fun e => by rw [e] at h; exact lt_irrefl _ h
  rcases u with y | x <;> rcases w with y' | x'
  · have hlt := vtxEquiv_inl_lt (n := n) (k := k) y'
    simp only [adjNum, hlt, ↓reduceIte, layered_adj_inl_inl, ne_eq, true_iff]
    exact fun e => hne (by rw [e])
  · have hlt := vtxEquiv_inl_lt (n := n) (k := k) y
    have hge : groupVertices n k ≤ (vtxEquiv n k (.inr x') : ℕ) := by
      rw [vtxEquiv_inr]
      omega
    simp only [adjNum, show ¬ (vtxEquiv n k (.inr x') : ℕ) < groupVertices n k by omega,
      show ¬ groupVertices n k ≤ (vtxEquiv n k (.inl y) : ℕ) by omega, ↓reduceIte,
      layered_adj_inl_inr]
    exact crossNum_iff y x'
  · have hlt := vtxEquiv_inl_lt (n := n) (k := k) y'
    have hge : groupVertices n k ≤ (vtxEquiv n k (.inr x) : ℕ) := by
      rw [vtxEquiv_inr]
      omega
    omega
  · have hge : groupVertices n k ≤ (vtxEquiv n k (.inr x) : ℕ) := by
      rw [vtxEquiv_inr]
      omega
    simp only [adjNum, show ¬ (vtxEquiv n k (.inr x') : ℕ) < groupVertices n k by omega, hge,
      ↓reduceIte, layered_adj_inr_inr, ne_eq, true_iff]
    exact fun e => hne (by rw [e])

private theorem graph_adj_iff (u w : Vtx n (groupCopies n k) (pairCopies n)) :
    (Graph (instanceOf n k E)).Adj (vtxEquiv n k u) (vtxEquiv n k w) ↔
      (layered n (groupCopies n k) (pairCopies n) E).Adj u w := by
  simp only [Graph, instanceOf, edgeGraph, SimpleGraph.fromRel_adj, mem_edgeList, ne_eq]
  rcases lt_trichotomy (vtxEquiv n k u : ℕ) (vtxEquiv n k w) with h | h | h
  · rw [← adjNum_iff h]
    constructor
    · rintro ⟨-, ⟨-, -, hadj⟩ | ⟨h', -⟩⟩
      · exact hadj
      · omega
    · exact fun hadj => ⟨fun e => by rw [e] at h; exact lt_irrefl _ h,
        Or.inl ⟨h, (vtxEquiv n k w).isLt, hadj⟩⟩
  · have huw : u = w := (vtxEquiv n k).injective (Fin.ext h)
    subst huw
    simp
  · rw [(layered n (groupCopies n k) (pairCopies n) E).adj_comm, ← adjNum_iff h]
    constructor
    · rintro ⟨-, ⟨h', -⟩ | ⟨-, -, hadj⟩⟩
      · omega
      · exact hadj
    · exact fun hadj => ⟨fun e => by rw [e] at h; exact lt_irrefl _ h,
        Or.inr ⟨h, (vtxEquiv n k u).isLt, hadj⟩⟩

-- Two distinct vertices on the same side of `groupVertices n k` are adjacent.
private theorem graph_adj_of_side {u v : Fin (numVertices n k)} (hne : u ≠ v)
    (h : ((u : ℕ) < groupVertices n k ∧ (v : ℕ) < groupVertices n k) ∨
      (groupVertices n k ≤ u ∧ groupVertices n k ≤ v)) :
    (Graph (instanceOf n k E)).Adj u v := by
  simp only [Graph, instanceOf, edgeGraph, SimpleGraph.fromRel_adj, mem_edgeList]
  refine ⟨hne, ?_⟩
  have hval : (u : ℕ) ≠ v := fun e => hne (Fin.ext e)
  rcases Nat.lt_or_gt_of_ne hval with hlt | hlt
  · refine Or.inl ⟨hlt, v.isLt, ?_⟩
    unfold adjNum
    split_ifs <;> first | rfl | omega
  · refine Or.inr ⟨hlt, u.isLt, ?_⟩
    unfold adjNum
    split_ifs <;> first | rfl | omega

-- Well-formedness and feasibility

-- A bijection that maps edges back to edges carries path decompositions forward.
private theorem hasPathwidthAtMost_of_equiv {V V' : Type*} {G : SimpleGraph V} {H : SimpleGraph V'}
    (e : V ≃ V') (he : ∀ u v, H.Adj (e u) (e v) → G.Adj u v) {K : ℕ}
    (h : G.HasPathwidthAtMost K) : H.HasPathwidthAtMost K := by
  obtain ⟨r, B, hB, hsize⟩ := h
  refine ⟨r, fun t => (B t).map e.toEmbedding, ⟨fun w => ?_, fun w₁ w₂ hw => ?_,
    fun w a b c hab hbc ha hc => ?_⟩, fun t => by simpa using hsize t⟩
  · obtain ⟨t, ht⟩ := hB.1 (e.symm w)
    exact ⟨t, mem_map_equiv.mpr ht⟩
  · obtain ⟨t, h₁, h₂⟩ := hB.2.1 _ _ (he (e.symm w₁) (e.symm w₂) (by simpa using hw))
    exact ⟨t, mem_map_equiv.mpr h₁, mem_map_equiv.mpr h₂⟩
  · rw [mem_map_equiv] at ha hc ⊢
    exact hB.2.2 _ a b c hab hbc ha hc

private theorem feasible_instanceOf_iff :
    PathwidthChordalGraphsFeasible (instanceOf n k E) ↔
      (layered n (groupCopies n k) (pairCopies n) E).HasPathwidthAtMost (widthBound n k) := by
  change (Graph (instanceOf n k E)).HasPathwidthAtMost (widthBound n k) ↔ _
  constructor
  · exact hasPathwidthAtMost_of_equiv (vtxEquiv n k).symm fun a b h => by
      simpa using (graph_adj_iff (E := E) ((vtxEquiv n k).symm a) ((vtxEquiv n k).symm b)).mpr h
  · exact hasPathwidthAtMost_of_equiv (vtxEquiv n k) fun u w h => (graph_adj_iff u w).mp h

private theorem wellFormed_instanceOf : WellFormed (instanceOf n k E) := by
  refine ⟨⟨?_, fun e he => ?_⟩, ?_, ?_⟩
  · refine List.nodup_flatMap.mpr ⟨fun b _ => List.nodup_flatMap.mpr ⟨fun a _ => ?_,
      List.nodup_range.imp fun {a a'} hne => ?_⟩, List.nodup_range.imp fun {b b'} hne => ?_⟩
    · split_ifs
      · exact List.nodup_singleton _
      · exact List.nodup_nil
    · intro p hp hp'
      dsimp only at hp hp'
      split_ifs at hp hp' <;> simp_all
    · intro p hp hp'
      obtain ⟨a, -, hpa⟩ := List.mem_flatMap.mp hp
      obtain ⟨a', -, hpa'⟩ := List.mem_flatMap.mp hp'
      split_ifs at hpa hpa' <;> simp_all
  · obtain ⟨a, b⟩ := e
    obtain ⟨hab, hb, -⟩ := mem_edgeList.mp he
    exact ⟨by change a < numVertices n k; omega, hb, by omega,
      fun h => by have := (mem_edgeList.mp h).1; omega⟩
  · refine ⟨fun u v => (u : ℕ) < groupVertices n k ∧ groupVertices n k ≤ (v : ℕ) ∧
      ¬ (Graph (instanceOf n k E)).Adj u v,
      { irrefl := fun u h => by omega, trans := fun u v w h₁ h₂ => by omega }, fun u v => ?_⟩
    rw [SimpleGraph.compl_adj]
    constructor
    · rintro ⟨hne, hnadj⟩
      by_cases hu : (u : ℕ) < groupVertices n k <;> by_cases hv : (v : ℕ) < groupVertices n k
      · exact absurd (graph_adj_of_side hne (Or.inl ⟨hu, hv⟩)) hnadj
      · exact Or.inl ⟨hu, by omega, hnadj⟩
      · exact Or.inr ⟨hv, by omega, fun h => hnadj h.symm⟩
      · exact absurd (graph_adj_of_side hne (Or.inr ⟨by omega, by omega⟩)) hnadj
    · rintro (⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩)
      · exact ⟨fun e => by rw [e] at h₁; omega, h₃⟩
      · exact ⟨fun e => by rw [e] at h₂; omega, fun h => h₃ h.symm⟩
  · have h := widthBound_add_one n k
    have : 4 ≤ pairCopies n := by rw [pairCopies]; nlinarith
    have : 4 ≤ (n + 1) * (n + 1) * pairCopies n := by nlinarith
    change 0 < widthBound n k
    omega

-- Cliques

private theorem joins_iff {bits : List Bool} (hb : bits.length = (pairs n).length) {i j : ℕ}
    (hij : i < j) (hj : j < n) :
    joins (edgesOfBits n bits) i j = true ↔ adjBits n bits i j = true := by
  rw [joins, decide_eq_true_iff, ← mem_edges hb hij hj]
  exact or_iff_left fun h => absurd (edge_increasing h).1 (by simpa using hij.le.not_gt)

private theorem deficient_eq_false_iff {i j : ℕ} :
    deficient n E i j = false ↔ i ≠ n ∧ (i < j → j < n → joins E i j = true) := by
  unfold deficient
  cases h : joins E i j <;> by_cases h₁ : i = n <;> by_cases h₂ : i < j <;>
    by_cases h₃ : j < n <;> simp [h₁, h₂, h₃]

private theorem deficit_eq_zero_iff {S : Finset (Fin (n + 1))} :
    deficit n E S = 0 ↔ ∀ i ∈ S, ∀ j ∈ S, deficient n E i j = false := by
  rw [deficit, card_eq_zero, filter_eq_empty_iff]
  simp only [mem_product, and_imp, Bool.not_eq_true]
  exact ⟨fun h i hi j hj => @h (i, j) hi hj, fun h p hp hp' => h _ hp _ hp'⟩

private theorem exists_clique_iff {bits : List Bool} (hb : bits.length = (pairs n).length) :
    (∃ s, (toGraph n bits).IsNClique k s) ↔
      ∃ T : Finset (Fin (n + 1)), T.card = k ∧ deficit n (edgesOfBits n bits) T = 0 := by
  simp only [deficit_eq_zero_iff]
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨s.map Fin.castSuccEmb, by rw [card_map, hs.card_eq], fun i hi j hj => ?_⟩
    obtain ⟨i, hi₀, rfl⟩ := mem_map.mp hi
    obtain ⟨j, hj₀, rfl⟩ := mem_map.mp hj
    refine deficient_eq_false_iff.mpr ⟨i.isLt.ne, fun hij _ => (joins_iff hb hij j.isLt).mpr ?_⟩
    exact (hs.isClique hi₀ hj₀ (fun e => by rw [e] at hij; exact lt_irrefl _ hij)).2
  · rintro ⟨T, hT, hdef⟩
    have hlast (v : Fin (n + 1)) (hv : v ∈ T) : (v : ℕ) < n := by
      have := (deficient_eq_false_iff.mp (hdef v hv v hv)).1
      omega
    refine ⟨univ.filter fun i : Fin n => Fin.castSucc i ∈ T, ?_⟩
    have hmap : (univ.filter fun i : Fin n => Fin.castSucc i ∈ T).map Fin.castSuccEmb = T := by
      ext v
      simp only [mem_map, mem_filter, mem_univ, true_and, Fin.castSuccEmb_apply]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact hi
      · intro hv
        exact ⟨⟨v, hlast v hv⟩, by simpa using hv, Fin.ext rfl⟩
    rw [SimpleGraph.isNClique_iff]
    refine ⟨fun i hi j hj hne => ?_, by rw [← card_map Fin.castSuccEmb, hmap, hT]⟩
    have hi' : Fin.castSucc i ∈ T := (mem_filter.mp hi).2
    have hj' : Fin.castSucc j ∈ T := (mem_filter.mp hj).2
    have key (a b : Fin n) (ha : Fin.castSucc a ∈ T) (hb' : Fin.castSucc b ∈ T)
        (hab : (a : ℕ) < b) : (toGraph n bits).Adj a b :=
      ⟨fun e => by rw [e] at hab; exact lt_irrefl _ hab, (joins_iff hb hab b.isLt).mp
        ((deficient_eq_false_iff.mp (hdef _ ha _ hb')).2 hab b.isLt)⟩
    rcases Nat.lt_or_gt_of_ne (fun e => hne (Fin.ext e)) with h | h
    · exact key i j hi' hj' h
    · exact (key j i hj' hi' h).symm

-- The map on bit strings

-- A fixed no-instance: its bound `0` is not positive.
private def noInstance : PathwidthChordalGraphsInstance := (0, [], 0)

private def reduceTuple (n : ℕ) (E : List (ℕ × ℕ)) (k : ℕ) : PathwidthChordalGraphsInstance :=
  if k ≤ n then instanceOf n k E else noInstance

private theorem noInstance_rejected :
    pathwidthCocomparabilityGraphsDec (bitEncode noInstance) = false := by
  simp [pathwidthCocomparabilityGraphsDec, bitDecode_bitEncode, noInstance, WellFormed]

private theorem dec_reduceTuple_iff {bits : List Bool} (hb : bits.length = (pairs n).length) :
    pathwidthCocomparabilityGraphsDec (bitEncode (reduceTuple n (edgesOfBits n bits) k)) = true ↔
      ∃ s, (toGraph n bits).IsNClique k s := by
  by_cases hkn : k ≤ n
  · simp only [reduceTuple, hkn, ↓reduceIte, pathwidthCocomparabilityGraphsDec,
      bitDecode_bitEncode, decide_eq_true_eq]
    rw [and_iff_right wellFormed_instanceOf, feasible_instanceOf_iff, exists_clique_iff hb]
    constructor
    · intro h
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact ⟨∅, by simp, by simp [deficit]⟩
      · exact exists_deficit_eq_zero hk hkn h
    · rintro ⟨T, hT, hdef⟩
      exact hasPathwidthAtMost_of_clique hkn T hT hdef
  · simp only [reduceTuple, hkn, ↓reduceIte, noInstance_rejected, Bool.false_eq_true, false_iff]
    rintro ⟨s, hs⟩
    exact hkn (hs.card_eq ▸ (s.card_le_univ.trans_eq (Fintype.card_fin n)))

-- The CLIQUE instance read from a bit string by the CLIQUE-to-DENSEST-k-SUBGRAPH conversion, or
-- the tuple `(0, [], 1, 0)` with `k > n` when it does not parse.
private def readTuple (x : List Bool) : ℕ × List (ℕ × ℕ) × ℕ × ℕ :=
  (bitDecode (α := ℕ × List (ℕ × ℕ) × ℕ × ℕ) (cliqueToDensest x)).elim (0, [], 1, 0) fun p => p

-- The vertex count is capped by the input length, which bounds the size of the output; the cap
-- leaves every parsed instance unchanged.
private def reduceString (x : List Bool) : List Bool :=
  bitEncode (reduceTuple (min (readTuple x).1 x.length) (readTuple x).2.1 (readTuple x).2.2.1)

-- An input that the conversion maps to the empty bit string reads as `(0, [], 1, 0)`, whose
-- target exceeds its vertex count.
private theorem reduceString_eq_noInstance {x : List Bool} (hx : cliqueToDensest x = []) :
    reduceString x = bitEncode noInstance := by
  have hread : readTuple x = (0, [], 1, 0) := by
    rw [readTuple, hx]
    rfl
  rw [reduceString, hread]
  simp [reduceTuple]

private theorem cliqueDec_eq (x : List Bool) :
    cliqueDec x = pathwidthCocomparabilityGraphsDec (reduceString x) := by
  rcases hx : decodeKG x with _ | ⟨k, n, bits⟩
  · rw [reduceString_eq_noInstance (by simp [cliqueToDensest, hx]), noInstance_rejected]
    exact kgDec_of_decodeKG_eq_none hx
  obtain rfl := decodeKG_eq_some_iff.mp hx
  by_cases hb : bits.length = (pairs n).length
  · have hread : readTuple (encodeKG k n bits) = (n, edgesOfBits n bits, k, k.choose 2) := by
      rw [readTuple, show cliqueToDensest (encodeKG k n bits) =
        bitEncode (n, edgesOfBits n bits, k, k.choose 2) by simp [cliqueToDensest, hb],
        bitDecode_bitEncode, Option.elim_some]
    have hlen : n ≤ (encodeKG k n bits).length := by simp [encodeKG]; omega
    rw [reduceString, hread]
    simp only [min_eq_left hlen]
    refine Bool.eq_iff_iff.mpr ?_
    rw [cliqueDec, kgDec_encodeKG_eq_true, and_iff_right hb, dec_reduceTuple_iff hb]
  · rw [reduceString_eq_noInstance (by simp [cliqueToDensest, hb]), noInstance_rejected]
    exact Bool.eq_false_iff.mpr fun h => hb (kgDec_encodeKG_eq_true.mp h).1

end MetaMathlibExt.Complexity.NPComplete.PathwidthCocomparabilityGraphs.Internal

-- Internal step of the reduction from CLIQUE to PATHWIDTH OF COCOMPARABILITY GRAPHS: the map on
-- bit strings is polynomial-time. It is written as a program over encoded data with the
-- combinators of `Cslib.Complexity.PolynomialEncoding.PolyRaw`. The vertex count of the output
-- is polynomial in the input length because `reduceString` caps the CLIQUE vertex count by it.

set_option autoImplicit false

namespace MetaMathlibExt.Complexity.NPComplete.PathwidthCocomparabilityGraphs.Internal

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding

-- The adjacency test

-- Whether `(i, j)` or `(j, i)` is an entry of `E`: the entries equal to one of them, each
-- replaced by `0`, form a nonempty list.
private theorem polyJoins :
    PolyRaw fun z : List (ℕ × ℕ) × (ℕ × ℕ) => joins z.1 z.2.1 z.2.2 := by
  have hi : PolyRaw fun c : (List (ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => c.1.2.1 :=
    PolyRaw.comp (g := fun z : List (ℕ × ℕ) × (ℕ × ℕ) => z.2.1) PolyRaw.fst PolyRaw.snd_fst
  have hj : PolyRaw fun c : (List (ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => c.1.2.2 :=
    PolyRaw.comp (g := fun z : List (ℕ × ℕ) × (ℕ × ℕ) => z.2.2) PolyRaw.fst PolyRaw.snd_snd
  have he₁ : PolyRaw fun c : (List (ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => c.2.1 :=
    PolyRaw.comp (g := fun e : ℕ × ℕ => e.1) PolyRaw.snd PolyRaw.fst
  have he₂ : PolyRaw fun c : (List (ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => c.2.2 :=
    PolyRaw.comp (g := fun e : ℕ × ℕ => e.2) PolyRaw.snd PolyRaw.snd
  have heq {f g : (List (ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
      PolyRaw fun c => decide (f c = g c) :=
    PolyRaw.comp (g := fun p : ℕ × ℕ => decide (p.1 = p.2)) (PolyRaw.pair hf hg) PolyRaw.natEq
  have hbody : PolyRaw fun c : (List (ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) =>
      if (decide (c.2.1 = c.1.2.1) && decide (c.2.2 = c.1.2.2) ||
        decide (c.2.1 = c.1.2.2) && decide (c.2.2 = c.1.2.1)) then [0] else [] :=
    PolyRaw.ite (PolyRaw.boolOp (· || ·) (PolyRaw.boolOp (· && ·) (heq he₁ hi) (heq he₂ hj))
      (PolyRaw.boolOp (· && ·) (heq he₁ hj) (heq he₂ hi))) (PolyRaw.const [0]) PolyRaw.nil
  have hlist := PolyRaw.listFlatMap (h := fun z : List (ℕ × ℕ) × (ℕ × ℕ) => z.1)
    (f := fun z e => if (decide (e.1 = z.2.1) && decide (e.2 = z.2.2) ||
      decide (e.1 = z.2.2) && decide (e.2 = z.2.1)) then [0] else []) PolyRaw.fst hbody
  refine (PolyRaw.comp (g := fun p : ℕ × ℕ => decide (p.1 < p.2))
    (PolyRaw.pair (PolyRaw.const 0) (PolyRaw.comp hlist PolyRaw.length)) PolyRaw.natLt).congr
    fun z => ?_
  obtain ⟨E, i, j⟩ := z
  dsimp only
  rw [joins]
  refine decide_eq_decide.mpr ?_
  rw [List.length_pos_iff, ne_eq, List.flatMap_eq_nil_iff]
  simp only [ite_eq_right_iff, reduceCtorEq, imp_false, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, not_forall, not_or, not_and, exists_prop]
  constructor
  · rintro ⟨⟨a, b⟩, he, h⟩
    by_cases h₁ : a = i ∧ b = j
    · obtain ⟨rfl, rfl⟩ := h₁
      exact Or.inl he
    · have h₂ : a = j ∧ b = i := by tauto
      obtain ⟨rfl, rfl⟩ := h₂
      exact Or.inr he
  · rintro (h | h)
    · exact ⟨(i, j), h, by tauto⟩
    · exact ⟨(j, i), h, by tauto⟩

-- `deficient n E i j`, in the context `((n, E), (i, j))`.
private theorem polyDeficient :
    PolyRaw fun c : (ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) => deficient c.1.1 c.1.2 c.2.1 c.2.2 := by
  have hn : PolyRaw fun c : (ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) => c.1.1 :=
    PolyRaw.comp (g := fun p : ℕ × List (ℕ × ℕ) => p.1) PolyRaw.fst PolyRaw.fst
  have hE : PolyRaw fun c : (ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) => c.1.2 :=
    PolyRaw.comp (g := fun p : ℕ × List (ℕ × ℕ) => p.2) PolyRaw.fst PolyRaw.snd
  have hi : PolyRaw fun c : (ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) => c.2.1 :=
    PolyRaw.comp (g := fun p : ℕ × ℕ => p.1) PolyRaw.snd PolyRaw.fst
  have hj : PolyRaw fun c : (ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) => c.2.2 :=
    PolyRaw.comp (g := fun p : ℕ × ℕ => p.2) PolyRaw.snd PolyRaw.snd
  have hjoin : PolyRaw fun c : (ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) => joins c.1.2 c.2.1 c.2.2 :=
    PolyRaw.comp (g := fun z : List (ℕ × ℕ) × (ℕ × ℕ) => joins z.1 z.2.1 z.2.2)
      (PolyRaw.pair hE PolyRaw.snd) polyJoins
  have hlt {f g : (ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
      PolyRaw fun c => decide (f c < g c) :=
    PolyRaw.comp (g := fun p : ℕ × ℕ => decide (p.1 < p.2)) (PolyRaw.pair hf hg) PolyRaw.natLt
  exact PolyRaw.boolOp (· || ·)
    (PolyRaw.comp (g := fun p : ℕ × ℕ => decide (p.1 = p.2)) (PolyRaw.pair hi hn) PolyRaw.natEq)
    (PolyRaw.boolOp (· && ·) (PolyRaw.boolOp (· && ·) (hlt hi hj) (hlt hj hn))
      (PolyRaw.boolOp (fun b _ => !b) hjoin hjoin))

-- `adjNum n k E a b`, in the context `((n, k, E), (a, b))`.
private theorem polyAdjNum : PolyRaw fun c : (ℕ × ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) =>
    adjNum c.1.1 c.1.2.1 c.1.2.2 c.2.1 c.2.2 := by
  have hn : PolyRaw fun c : (ℕ × ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) => c.1.1 :=
    PolyRaw.comp (g := fun p : ℕ × ℕ × List (ℕ × ℕ) => p.1) PolyRaw.fst PolyRaw.fst
  have hk : PolyRaw fun c : (ℕ × ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) => c.1.2.1 :=
    PolyRaw.comp (g := fun p : ℕ × ℕ × List (ℕ × ℕ) => p.2.1) PolyRaw.fst PolyRaw.snd_fst
  have hE : PolyRaw fun c : (ℕ × ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) => c.1.2.2 :=
    PolyRaw.comp (g := fun p : ℕ × ℕ × List (ℕ × ℕ) => p.2.2) PolyRaw.fst PolyRaw.snd_snd
  have ha : PolyRaw fun c : (ℕ × ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) => c.2.1 :=
    PolyRaw.comp (g := fun p : ℕ × ℕ => p.1) PolyRaw.snd PolyRaw.fst
  have hb : PolyRaw fun c : (ℕ × ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) => c.2.2 :=
    PolyRaw.comp (g := fun p : ℕ × ℕ => p.2) PolyRaw.snd PolyRaw.snd
  have hR : PolyRaw fun c : (ℕ × ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) => pairCopies c.1.1 :=
    PolyRaw.natMul (PolyRaw.natAdd hn (PolyRaw.const 2)) (PolyRaw.natAdd hn (PolyRaw.const 2))
  have hW : PolyRaw fun c : (ℕ × ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) => groupCopies c.1.1 c.1.2.1 :=
    PolyRaw.natMul (PolyRaw.natMul (PolyRaw.const 2) hk) hR
  have hY : PolyRaw fun c : (ℕ × ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) => groupVertices c.1.1 c.1.2.1 :=
    PolyRaw.natMul (PolyRaw.natAdd hn (PolyRaw.const 1)) hW
  -- The pair copy at offset `x = b - Y`: the pair index `x / R` and its groups.
  have hx : PolyRaw fun c : (ℕ × ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) =>
      c.2.2 - groupVertices c.1.1 c.1.2.1 := PolyRaw.natSub hb hY
  have hq : PolyRaw fun c : (ℕ × ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) =>
      (c.2.2 - groupVertices c.1.1 c.1.2.1) / pairCopies c.1.1 := PolyRaw.natDiv hx hR
  have hn1 : PolyRaw fun c : (ℕ × ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) => c.1.1 + 1 :=
    PolyRaw.natAdd hn (PolyRaw.const 1)
  have hi := PolyRaw.natDiv hq hn1
  have hj : PolyRaw fun c : (ℕ × ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) =>
      (c.2.2 - groupVertices c.1.1 c.1.2.1) / pairCopies c.1.1 % (c.1.1 + 1) :=
    (PolyRaw.natSub hq (PolyRaw.natMul hn1 (PolyRaw.natDiv hq hn1))).congr fun _ =>
      Nat.mod_eq_sub_mul_div.symm
  have hc : PolyRaw fun c : (ℕ × ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) =>
      (c.2.2 - groupVertices c.1.1 c.1.2.1) % pairCopies c.1.1 :=
    (PolyRaw.natSub hx (PolyRaw.natMul hR (PolyRaw.natDiv hx hR))).congr fun _ =>
      Nat.mod_eq_sub_mul_div.symm
  have hv := PolyRaw.natDiv ha hW
  have heq {f g : (ℕ × ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
      PolyRaw fun c => decide (f c = g c) :=
    PolyRaw.comp (g := fun p : ℕ × ℕ => decide (p.1 = p.2)) (PolyRaw.pair hf hg) PolyRaw.natEq
  have hlt {f g : (ℕ × ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
      PolyRaw fun c => decide (f c < g c) :=
    PolyRaw.comp (g := fun p : ℕ × ℕ => decide (p.1 < p.2)) (PolyRaw.pair hf hg) PolyRaw.natLt
  have hdef : PolyRaw fun c : (ℕ × ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) =>
      deficient c.1.1 c.1.2.2
        ((c.2.2 - groupVertices c.1.1 c.1.2.1) / pairCopies c.1.1 / (c.1.1 + 1))
        ((c.2.2 - groupVertices c.1.1 c.1.2.1) / pairCopies c.1.1 % (c.1.1 + 1)) :=
    PolyRaw.comp (PolyRaw.pair (PolyRaw.pair hn hE) (PolyRaw.pair hi hj)) polyDeficient
  have hcross : PolyRaw fun c : (ℕ × ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) =>
      crossNum c.1.1 c.1.2.1 c.1.2.2 c.2.1 (c.2.2 - groupVertices c.1.1 c.1.2.1) :=
    PolyRaw.boolOp (· || ·) (PolyRaw.boolOp (· || ·)
      (PolyRaw.boolOp (· && ·) hdef (heq hc (PolyRaw.const 0))) (heq hv hi)) (heq hv hj)
  refine (PolyRaw.ite (hlt hb hY) (PolyRaw.const true)
    (PolyRaw.ite (PolyRaw.boolOp (fun b _ => !b) (hlt ha hY) (hlt ha hY)) (PolyRaw.const true)
      hcross)).congr fun c => ?_
  simp only [adjNum, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, not_lt]

-- Bounds for the loops

private theorem numVertices_le {n k L : ℕ} (hn : n ≤ L) (hk : k ≤ n) :
    numVertices n k ≤ 3 * (L + 2) ^ 4 := by
  have h₁ : (n + 1) * (2 * k * ((n + 2) * (n + 2))) ≤ 2 * (n + 2) ^ 4 :=
    calc (n + 1) * (2 * k * ((n + 2) * (n + 2)))
        ≤ (n + 2) * (2 * (n + 2) * ((n + 2) * (n + 2))) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (by omega)))
      _ = 2 * (n + 2) ^ 4 := by ring
  have h₂ : (n + 1) * (n + 1) * ((n + 2) * (n + 2)) ≤ (n + 2) ^ 4 :=
    calc (n + 1) * (n + 1) * ((n + 2) * (n + 2))
        ≤ (n + 2) * (n + 2) * ((n + 2) * (n + 2)) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))
      _ = (n + 2) ^ 4 := by ring
  have h₃ : (n + 2) ^ 4 ≤ (L + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  unfold numVertices groupVertices groupCopies pairCopies
  omega

-- The map on bit strings

-- The parsed vertex count, capped by the input length, and the target size, capped by that.
private def capN (x : List Bool) : ℕ := min (readTuple x).1 x.length

private def capK (x : List Bool) : ℕ := min (readTuple x).2.2.1 (capN x)

-- The parsed tuple: decode the output of the CLIQUE-to-DENSEST-k-SUBGRAPH conversion.
private theorem polyReadTuple : PolyRaw readTuple :=
  PolyRaw.of_bits
    (Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction.isPolyTime_cliqueToDensest.comp
      (PolyRaw.decodeElim
        (polyCanonical_prod polyCanonical_nat (polyCanonical_prod
          (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
          (polyCanonical_prod polyCanonical_nat polyCanonical_nat)))
        (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat (FrameLoop.polyDecodable_prod
          (FrameLoop.polyDecodable_list
            (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat FrameLoop.polyDecodable_nat))
          (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat FrameLoop.polyDecodable_nat)))
        PolyRaw.id (0, [], 1, 0)))

private theorem polyTupleN : PolyRaw fun x : List Bool => (readTuple x).1 :=
  PolyRaw.comp (g := fun t : ℕ × List (ℕ × ℕ) × ℕ × ℕ => t.1) polyReadTuple PolyRaw.fst

private theorem polyEdges : PolyRaw fun x : List Bool => (readTuple x).2.1 :=
  PolyRaw.comp (g := fun t : ℕ × List (ℕ × ℕ) × ℕ × ℕ => t.2.1) polyReadTuple PolyRaw.snd_fst

private theorem polyTupleK : PolyRaw fun x : List Bool => (readTuple x).2.2.1 :=
  PolyRaw.comp (g := fun t : ℕ × List (ℕ × ℕ) × ℕ × ℕ => t.2.2.1) polyReadTuple
    (PolyRaw.comp (g := fun s : List (ℕ × ℕ) × ℕ × ℕ => s.2.1) PolyRaw.snd PolyRaw.snd_fst)

private theorem polyCapN : PolyRaw capN :=
  (PolyRaw.ite (PolyRaw.comp (g := fun p : ℕ × ℕ => decide (p.1 < p.2))
    (PolyRaw.pair polyTupleN PolyRaw.length) PolyRaw.natLt) polyTupleN PolyRaw.length).congr
    fun x => by
      by_cases h : (readTuple x).1 < x.length
      · simp [capN, h, min_eq_left h.le]
      · simp [capN, h, min_eq_right (not_lt.mp h)]

private theorem polyCapK : PolyRaw capK :=
  (PolyRaw.ite (PolyRaw.comp (g := fun p : ℕ × ℕ => decide (p.1 < p.2))
    (PolyRaw.pair polyTupleK polyCapN) PolyRaw.natLt) polyTupleK polyCapN).congr
    fun x => by
      by_cases h : (readTuple x).2.2.1 < capN x
      · simp [capK, h, min_eq_left h.le]
      · simp [capK, h, min_eq_right (not_lt.mp h)]

private theorem polyNum : PolyRaw fun x : List Bool => numVertices (capN x) (capK x) :=
  PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.natAdd polyCapN (PolyRaw.const 1))
      (PolyRaw.natMul (PolyRaw.natMul (PolyRaw.const 2) polyCapK)
        (PolyRaw.natMul (PolyRaw.natAdd polyCapN (PolyRaw.const 2))
          (PolyRaw.natAdd polyCapN (PolyRaw.const 2)))))
    (PolyRaw.natMul (PolyRaw.natMul (PolyRaw.natAdd polyCapN (PolyRaw.const 1))
        (PolyRaw.natAdd polyCapN (PolyRaw.const 1)))
      (PolyRaw.natMul (PolyRaw.natAdd polyCapN (PolyRaw.const 2))
        (PolyRaw.natAdd polyCapN (PolyRaw.const 2))))

private theorem num_le (x : List Bool) : numVertices (capN x) (capK x) ≤ 3 * (x.length + 2) ^ 4 :=
  numVertices_le (min_le_right _ _) (min_le_right _ _)

-- The second vertex `b` of a pair, capped by the vertex count so that the inner loop is bounded
-- in every context; below the vertex count the cap changes nothing.
private theorem polyCap : PolyRaw fun p : List Bool × ℕ =>
    if decide (p.2 < numVertices (capN p.1) (capK p.1)) then p.2
    else numVertices (capN p.1) (capK p.1) :=
  PolyRaw.ite (PolyRaw.comp (g := fun p : ℕ × ℕ => decide (p.1 < p.2)) (PolyRaw.pair PolyRaw.snd
      (PolyRaw.comp (g := fun x : List Bool => numVertices (capN x) (capK x)) PolyRaw.fst polyNum))
      PolyRaw.natLt)
    PolyRaw.snd
    (PolyRaw.comp (g := fun x : List Bool => numVertices (capN x) (capK x)) PolyRaw.fst polyNum)

private theorem cap_le (p : List Bool × ℕ) :
    (if decide (p.2 < numVertices (capN p.1) (capK p.1)) then p.2
      else numVertices (capN p.1) (capK p.1)) ≤
      (3 * (Polynomial.X + 2) ^ 4 : Polynomial ℕ).eval (bitEncode p).length := by
  have hlen : p.1.length ≤ (bitEncode p).length := by
    rw [PolyRaw.encode_prod, List.length_append, length_delimit]
    have := PolyRaw.length_le_encode_list p.1
    omega
  have hcap : (if decide (p.2 < numVertices (capN p.1) (capK p.1)) then p.2
      else numVertices (capN p.1) (capK p.1)) ≤ numVertices (capN p.1) (capK p.1) := by
    split_ifs with h
    · simp only [decide_eq_true_eq] at h
      omega
    · exact le_rfl
  have hpow : 3 * (p.1.length + 2) ^ 4 ≤ 3 * ((bitEncode p).length + 2) ^ 4 :=
    Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left (by omega) 4)
  simpa using (hcap.trans (num_le p.1)).trans hpow

private theorem polyEdgeList :
    PolyRaw fun x : List Bool => edgeList (capN x) (capK x) (readTuple x).2.1 := by
  have hparams : PolyRaw fun x : List Bool => (capN x, capK x, (readTuple x).2.1) :=
    PolyRaw.pair polyCapN (PolyRaw.pair polyCapK polyEdges)
  have hadj : PolyRaw fun c : (List Bool × ℕ) × ℕ =>
      adjNum (capN c.1.1) (capK c.1.1) (readTuple c.1.1).2.1 c.2 c.1.2 :=
    PolyRaw.comp (PolyRaw.pair (PolyRaw.comp (PolyRaw.comp PolyRaw.fst PolyRaw.fst) hparams)
      (PolyRaw.pair PolyRaw.snd (PolyRaw.comp PolyRaw.fst PolyRaw.snd))) polyAdjNum
  have hbody : PolyRaw fun c : (List Bool × ℕ) × ℕ =>
      if adjNum (capN c.1.1) (capK c.1.1) (readTuple c.1.1).2.1 c.2 c.1.2 then [(c.2, c.1.2)]
      else [] :=
    PolyRaw.ite hadj (PolyRaw.singleton (PolyRaw.pair PolyRaw.snd
      (PolyRaw.comp PolyRaw.fst PolyRaw.snd))) PolyRaw.nil
  have hinner := PolyRaw.listFlatMap (h := fun p : List Bool × ℕ => List.range
      (if decide (p.2 < numVertices (capN p.1) (capK p.1)) then p.2
        else numVertices (capN p.1) (capK p.1)))
    (f := fun p a => if adjNum (capN p.1) (capK p.1) (readTuple p.1).2.1 a p.2 then [(a, p.2)]
      else [])
    (PolyRaw.range polyCap _ cap_le) hbody
  have houter := PolyRaw.listFlatMap
    (h := fun x : List Bool => List.range (numVertices (capN x) (capK x)))
    (f := fun x b => (List.range (if decide (b < numVertices (capN x) (capK x)) then b
        else numVertices (capN x) (capK x))).flatMap fun a =>
      if adjNum (capN x) (capK x) (readTuple x).2.1 a b then [(a, b)] else [])
    (PolyRaw.range polyNum (3 * (Polynomial.X + 2) ^ 4) fun x => by
      have hpow : 3 * (x.length + 2) ^ 4 ≤ 3 * ((bitEncode x).length + 2) ^ 4 :=
        Nat.mul_le_mul_left 3
          (Nat.pow_le_pow_left (Nat.add_le_add_right (PolyRaw.length_le_encode_list x) 2) 4)
      simpa using (num_le x).trans hpow) hinner
  refine houter.congr fun x => ?_
  rw [edgeList]
  refine List.flatMap_congr fun b hb => ?_
  simp only [decide_eq_true (List.mem_range.mp hb), ↓reduceIte]

private theorem polyInstance : PolyRaw fun x : List Bool =>
    if !decide (capN x < (readTuple x).2.2.1) then
      (numVertices (capN x) (capK x), edgeList (capN x) (capK x) (readTuple x).2.1,
        widthBound (capN x) (capK x))
    else noInstance := by
  have hK : PolyRaw fun x : List Bool => widthBound (capN x) (capK x) :=
    PolyRaw.natSub (PolyRaw.natAdd
      (PolyRaw.natMul (PolyRaw.natMul (PolyRaw.natAdd polyCapN (PolyRaw.const 1))
        (PolyRaw.natAdd polyCapN (PolyRaw.const 1)))
        (PolyRaw.natMul (PolyRaw.natAdd polyCapN (PolyRaw.const 2))
          (PolyRaw.natAdd polyCapN (PolyRaw.const 2))))
      (PolyRaw.natMul (PolyRaw.natAdd (PolyRaw.natMul polyCapK polyCapK)
          (PolyRaw.natMul (PolyRaw.const 2) polyCapK))
        (PolyRaw.natMul (PolyRaw.natAdd polyCapN (PolyRaw.const 2))
          (PolyRaw.natAdd polyCapN (PolyRaw.const 2))))) (PolyRaw.const 1)
  have hlt : PolyRaw fun x : List Bool => decide (capN x < (readTuple x).2.2.1) :=
    PolyRaw.comp (g := fun p : ℕ × ℕ => decide (p.1 < p.2)) (PolyRaw.pair polyCapN polyTupleK)
      PolyRaw.natLt
  exact PolyRaw.ite (PolyRaw.boolOp (fun b _ => !b) hlt hlt) (PolyRaw.pair polyNum
      (PolyRaw.pair polyEdgeList hK)) (PolyRaw.const noInstance)

private theorem isPolyTime_reduceString : IsPolyTime reduceString := by
  have h := (PolyRaw.isPolyTime polyInstance).comp KeyTheorems.PHCollapse.polyEncode
  have hfun : reduceString = fun x => bitEncode
      (if !decide (capN x < (readTuple x).2.2.1) then
        (numVertices (capN x) (capK x), edgeList (capN x) (capK x) (readTuple x).2.1,
          widthBound (capN x) (capK x))
      else noInstance) := by
    funext x
    change bitEncode (reduceTuple (capN x) (readTuple x).2.1 (readTuple x).2.2.1) = _
    congr 1
    unfold reduceTuple
    by_cases hk : (readTuple x).2.2.1 ≤ capN x
    · have hkk : capK x = (readTuple x).2.2.1 := min_eq_left hk
      simp only [hk, ↓reduceIte, Nat.not_lt.mpr hk, decide_false, Bool.not_false, instanceOf,
        hkk]
    · simp only [hk, ↓reduceIte, Nat.lt_of_not_le hk, decide_true, Bool.not_true,
        Bool.false_eq_true]
  rw [hfun]
  exact h

end MetaMathlibExt.Complexity.NPComplete.PathwidthCocomparabilityGraphs.Internal

namespace MetaMathlibExt.Complexity.NPComplete.PathwidthCocomparabilityGraphs

/-- **SAT reduces to PATHWIDTH OF COCOMPARABILITY GRAPHS.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Habib and Möhring (1994); Arnborg, Corneil, and
Proskurowski (1987); Kloks, Kratsch, and Spinrad (1993). -/
public theorem satDec_polyManyOneRed_pathwidthCocomparabilityGraphs :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec pathwidthCocomparabilityGraphsDec :=
  -- Through CLIQUE: a CLIQUE instance on `n` vertices with target `k ≤ n` becomes a cobipartite
  -- graph (its complement is bipartite, hence a comparability graph). With `R = (n + 2)²`, each
  -- vertex and one dummy vertex become a group of `2 k R` copies, each ordered pair of groups
  -- becomes `R` copies joined to the copies of its two groups, and the first copy of a pair
  -- whose first group is the dummy, or of two real vertices `i < j` that are not adjacent, is
  -- joined to every group copy. The pathwidth is at most `(n + 1)² R + (k² + 2 k) R - 1`
  -- exactly when there is a clique of `k` vertices; other inputs go to a fixed no-instance. The
  -- weights and the budget follow the reduction from CLIQUE in
  -- `SequencingToMinimizeMaximumCumulativeCostHardness`, which takes `R = (n + 1)²`; the graph,
  -- the path decompositions and the proofs are derived here, in the private declarations of this
  -- module.
  Cslib.Complexity.Karp.satDec_polyManyOneRed_cliqueDec.trans
    ⟨Internal.reduceString, Internal.isPolyTime_reduceString, Internal.cliqueDec_eq⟩

end MetaMathlibExt.Complexity.NPComplete.PathwidthCocomparabilityGraphs

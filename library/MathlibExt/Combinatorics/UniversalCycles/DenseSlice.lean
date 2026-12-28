/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.GridRule
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Ring
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.BigOperators
public import MathlibExt.Combinatorics.UniversalCycles.BlockPacking
public import MathlibExt.Combinatorics.UniversalCycles.OrderedRoot
public import MathlibExt.Combinatorics.UniversalCycles.LinkPath
import MathlibExt.Combinatorics.UniversalCycles.PathRuns
import MathlibExt.Combinatorics.UniversalCycles.CommonNeighbors
import MathlibExt.Combinatorics.UniversalCycles.Vortex

/-!
# Removing one dense exterior slice without spending heavily in lower slices
-/

namespace MathlibExt.Combinatorics.UniversalCycles

/-- **Edges up to a fixed exterior multiplicity.** Given $S\subseteq U$, the lower layers
through $j$ consist of the $r$-sets in $U$ with at most $j$ vertices outside $S$. The
same formula is defined for nonnested sets as well.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: cover-down stratification; lower layers)][glockKuhnLoOsthus2023]. -/
@[expose] public def lowerLayers {V : Type*} [DecidableEq V] (U S : Finset V) (r j : ℕ) :=
  (U.powersetCard r).filter fun e ↦ (e \ S).card ≤ j

/-- **Common supply from the lower layers alone.** Let $r\ge2$, $a>0$, $Y\subseteq S$,
$a|Y|\ge n$, $4ar(r-1)\le n$ and $4ar\le d$. If the missing maximum $(r-1)$-degree
in the layers of exterior multiplicity at most $j$ is at most $\lfloor n/d\rfloor$, any
at most $r$ constraints of size $r-1$ and exterior multiplicity at most $j$ share at
least $\lfloor n/(4a)\rfloor$ extensions in $Y$ within those available layers.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: cover-down; lower-layer common supply)][glockKuhnLoOsthus2023]. -/
public theorem lower_layer_common_supply {n r j a d : ℕ} (hr : 2 ≤ r) (ha : 0 < a)
    (S Y : Finset (Fin n))
    (ys : Y ⊆ S) (large : n ≤ a * Y.card) (fixed : 4 * a * r * (r - 1) ≤ n)
    (denom : 4 * a * r ≤ d)
    (H : Finset (Finset (Fin n))) (miss : ∀ s : Finset (Fin n), s.card = r - 1 →
      ((lowerLayers Finset.univ S r j \ H).filter (s ⊆ ·)).card ≤ n / d)
    (T : Finset (Finset (Fin n))) (ht : T.card ≤ r)
    (hs : ∀ s ∈ T, s.card = r - 1 ∧ (s \ S).card < j + 1) :
    n / (4 * a) ≤ (Y.filter fun z ↦
      ∀ s ∈ T, insert z s ∈ H ∩ lowerLayers Finset.univ S r j).card := by
  classical
  let B := lowerLayers Finset.univ S r j \ H
  let G := (Finset.univ : Finset (Fin n)).powersetCard r \ B
  let D := n / d
  have full : n - T.card * (r - 1 + D) ≤ (Finset.univ.filter fun z ↦ ∀ s ∈ T,
      z ∉ s ∧ insert z s ∈ G).card := by
    apply (common_neighbors_after_deletion B T (fun s he ↦ (hs s he).1)
      (fun s he ↦ miss s (hs s he).1)).trans (Finset.card_le_card ?_)
    intro z hz
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun s he ↦ ?_⟩
    obtain ⟨fresh, clean⟩ := (Finset.mem_filter.mp hz).2 s he
    exact ⟨fresh, Finset.mem_sdiff.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
      rw [Finset.card_insert_of_notMem fresh, (hs s he).1]; omega⟩, clean⟩⟩
  have paid := (Nat.mul_le_mul_right D denom).trans (Nat.mul_div_le n d)
  have base := Nat.mul_div_le n (4 * a)
  have need : n / (4 * a) + r * (r - 1 + D) ≤ Y.card := by
    apply Nat.le_of_mul_le_mul_left (c := 4 * a) _ (by omega)
    calc
      _ = 4 * a * (n / (4 * a)) + 4 * a * r * (r - 1) + 4 * a * r * D := by ring
      _ ≤ 4 * n := by omega
      _ ≤ _ := (Nat.mul_le_mul_left 4 large).trans_eq (Nat.mul_assoc ..).symm
  have cost := Nat.mul_le_mul_right (r - 1 + D) ht
  apply ((show n / (4 * a) ≤ Y.card - T.card * (r - 1 + D) by omega).trans
    (common_neighbors_in_subset G T Y full)).trans (Finset.card_le_card ?_)
  intro z hz
  obtain ⟨zy, good⟩ := Finset.mem_filter.mp hz
  simp only [Finset.mem_filter]
  refine ⟨zy, fun s he ↦ ?_⟩
  obtain ⟨fresh, ok⟩ := good s he
  have same : insert z s \ S = s \ S := by ext v; simp [Finset.mem_sdiff]; grind
  have shape : insert z s ∈ lowerLayers Finset.univ S r j := Finset.mem_filter.mpr
    ⟨(Finset.mem_sdiff.mp ok).1, by rw [same]; exact Nat.le_of_lt_succ (hs s he).2⟩
  refine Finset.mem_inter.mpr ⟨?_, shape⟩
  by_contra nope
  exact (Finset.mem_sdiff.mp ok).2 (Finset.mem_sdiff.mpr ⟨shape, nope⟩)

end MathlibExt.Combinatorics.UniversalCycles

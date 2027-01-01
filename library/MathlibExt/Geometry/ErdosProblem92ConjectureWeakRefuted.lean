/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/ErdosProblems/92.lean` (google-deepmind/formal-conjectures, commit
bcc513da238ecb22dcbd9063aebecc08b5d6b8a6):
Copyright 2025 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/

module

public import Mathlib.Analysis.Asymptotics.Defs
public import MathlibExt.Geometry.ErdosProblem92
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.UnitDistance.Basic
import MathlibExt.Combinatorics.SimpleGraph.MinDegreePathsCycles
import MathlibExt.Combinatorics.UnitDistanceConjectureFalse
import MathlibExt.Geometry.OrderedUnorderedUnitDistances

/-!
# The weak form of Erdős Problem 92

Let $f(n)$ be the largest number such that some set $A$ of $n$ points in the plane has at least
$f(n)$ points of $A$ equidistant from each $x\in A$. The bound $f(n)\leq n^{o(1)}$ is false.

This follows from the disproof of the unit distance conjecture, due to OpenAI, *Planar Point Sets
with Many Unit Distances*, 2026: for some $\delta>0$ there are arbitrarily large sets of $n$ points
in the plane with at least $n^{1+\delta}$ unit distances. The docstring of `conjectureWeak_refuted`
names the problem page that reports this consequence. This formalisation makes no claim of
independence or priority.

Source record `FC-ErdosProblem92`, ported from FormalConjectures `ErdosProblems/92.lean`.
-/

@[expose] public section

open Asymptotics Filter
open MathlibExt.Combinatorics.UnitDistanceConjectureFalseWanted.Combinatorics
open MathlibExt.Geometry.OrderedUnorderedUnitDistances

namespace MathlibExt.Geometry.ErdosProblem92Wanted

/--
Erdős Problem 92 asks whether $f(n)\leq n^{o(1)}$, where $f(n)$ is the largest number such that some
set $A$ of $n$ points in the plane has at least $f(n)$ points of $A$ equidistant from each $x\in A$.
It is posed in Erdős Problems, Problem 92 (erdosproblems.com/92), which reports (as of 28
November 2026) that “the recent disproof of [90] also disproves this”, Problem 90 citing a paper by
W. Sawin (arXiv:2605.20579, unrefereed).
-/
def conjectureWeak : Prop :=
  ∃ o : ℕ → ℝ,
    o =o[atTop] (1 : ℕ → ℝ) ∧ ∀ n, (f n : ℝ) ≤ n ^ (o n)

/--
Neither variant holds: the conjunction of the negations of `conjectureWeak` and `conjectureStrong`.
-/
def disprovedForm : Prop := ¬ conjectureWeak ∧ ¬ conjectureStrong

-- A unit-distance graph in the plane has minimum degree at most `f` of its order.
private theorem minDegree_le_f {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (U : G.UnitDistEmbedding (EuclideanSpace ℝ (Fin 2))) :
    G.minDegree ≤ f (Fintype.card V) := by
  classical
  rw [← Finset.card_univ, ← Finset.card_map U.p]
  refine attained _ Finset.univ_nonempty.map _ 1 fun x hx ↦ ?_
  obtain ⟨v, -, rfl⟩ := Finset.mem_map.mp hx
  apply (G.minDegree_le_degree v).trans
  rw [← G.card_neighborFinset_eq_degree, ← Finset.card_map U.p]
  apply Finset.card_le_card
  intro y hy
  obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hy
  have hvw := (G.mem_neighborFinset v w).mp hw
  exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨U.p.injective.ne hvw.ne',
    Finset.mem_map_of_mem _ (Finset.mem_univ w)⟩, U.unit_dist hvw⟩

-- Some `m ≤ #P` and `k < m` satisfy `k ≤ f m`, with `k` above the unit distances per point of `P`.
private theorem unitDistNum_lt_mul (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (hP : 0 < unitDistNum P) :
    ∃ m k : ℕ, m ≤ P.card ∧ k < m ∧ k ≤ f m ∧ unitDistNum P < k * P.card := by
  classical
  let G : SimpleGraph P :=
    { Adj x y := dist (x : EuclideanSpace ℝ (Fin 2)) y = 1
      symm := ⟨fun _ _ h ↦ (dist_comm _ _).trans h⟩
      loopless := ⟨fun x h ↦ by simp at h⟩ }
  have hG : Nat.card G.edgeSet = unitDistNum P := by
    have h : (Finset.univ.filter fun (x, y) ↦ G.Adj x y).card = 2 * unitDistNum P := by
      rw [← ordered_unit_distance_count P]
      refine Finset.card_nbij (fun xy ↦ (xy.1.1, xy.2.1)) ?_ ?_ ?_
      · rintro ⟨x, y⟩ h
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨x.2, y.2⟩, (Finset.mem_filter.mp h).2⟩
      · rintro ⟨x, y⟩ - ⟨x', y'⟩ - h
        exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
      · rintro ⟨x, y⟩ h
        obtain ⟨hxy, hd⟩ := Finset.mem_filter.mp h
        obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
        exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩, rfl⟩
    rw [← G.two_mul_card_edgeFinset, SimpleGraph.edgeFinset_card] at h
    rw [Nat.card_eq_fintype_card]
    omega
  obtain ⟨H, hH, hGH⟩ := G.exists_subgraph_edgesPerVertex_lt_minDegree
    (Set.nonempty_coe_sort.mp (Nat.card_pos_iff.mp (hG ▸ hP)).1)
  have hn : 0 < P.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr fun h ↦ by
    simp [h, distanceMultiplicity] at hP)
  have h : unitDistNum P < H.coe.minDegree * P.card := by
    have h := hGH.trans_lt hH
    rw [SimpleGraph.edgesPerVertex, hG, Fintype.card_coe, div_lt_iff₀ (by exact_mod_cast hn)] at h
    exact_mod_cast h
  have hne : Nonempty H.verts := by
    by_contra! hempty
    simp at h
  let U : G.UnitDistEmbedding (EuclideanSpace ℝ (Fin 2)) := ⟨Function.Embedding.subtype _, id⟩
  exact ⟨Fintype.card H.verts, H.coe.minDegree,
    (set_fintype_card_le_univ _).trans_eq (Fintype.card_coe P), H.coe.minDegree_lt_card,
    minDegree_le_f (U.copy H.coeCopy), h⟩

/--
**Negation of the weak form of Erdős Problem 92, as a statement.** This is the negation of
`conjectureWeak`: there is no function $o \colon \mathbb{N} \to \mathbb{R}$ with $o(n) \to 0$ such
that $f(n) \le n^{o(n)}$ for every $n$, where $f(n)$ is the largest number such that some set $A$ of
$n$ points in the plane has at least $f(n)$ points of $A$ equidistant from each $x\in A$.

As of 7 December 2026, the question that this negation answers is posed in Erdős Problems, Problem
92 (erdosproblems.com/92), which reports (as of 28 November 2026) that the conjecture is “a stronger
form of the unit distance conjecture (see [90]). As such the recent disproof of [90] also disproves
this”, Problem 90 citing a paper by W. Sawin (arXiv:2605.20579v1, unrefereed). This Lean statement
is not settled by the sources quoted here.

Source: Erdős Problems #92, https://www.erdosproblems.com/92; W. Sawin, An explicit lower bound for
the unit distance problem, arXiv:2605.20579v1 (2026, unrefereed),
https://arxiv.org/abs/2605.20579v1; Alon, Bloom, Gowers, Litt, Sawin, Shankar, Tsimerman, Wang,
Wood, Remarks on the disproof of the unit distance conjecture, arXiv:2605.20695v1 (2026,
unrefereed), https://arxiv.org/abs/2605.20695v1.
-/
public theorem conjectureWeak_refuted : ¬ conjectureWeak := by
  rintro ⟨o, ho, hf⟩
  obtain ⟨δ, hδ, hu⟩ := erdos_unit_distance_conjecture_false
  obtain ⟨M, hM⟩ := eventually_atTop.mp (((isLittleO_one_iff ℝ).mp ho).eventually_le_const hδ)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (((tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (M : ℝ))
  obtain ⟨n, P, hn, rfl, hP⟩ := hu (max N 1)
  have hn1 : 0 < P.card := by omega
  obtain ⟨m, k, hm, hkm, hkf, hlt⟩ := unitDistNum_lt_mul P (by
    have : (0 : ℝ) < (P.card : ℝ) ^ (1 + δ) := by positivity
    exact_mod_cast this.trans_le hP)
  have hk : (P.card : ℝ) ^ δ < k := by
    have h : (P.card : ℝ) ^ (1 + δ) < k * P.card := hP.trans_lt (by exact_mod_cast hlt)
    rw [Real.rpow_add (by positivity), Real.rpow_one, mul_comm] at h
    exact lt_of_mul_lt_mul_right h (Nat.cast_nonneg _)
  -- The part has more than `k > n ^ δ` points, so its size is unbounded as `n` grows.
  have hMm : M ≤ m := by
    have h : (M : ℝ) ≤ (P.card : ℝ) ^ δ := hN P.card (by omega)
    have h' : M < k := by exact_mod_cast h.trans_lt hk
    omega
  apply hk.not_ge
  calc (k : ℝ) ≤ f m := by exact_mod_cast hkf
    _ ≤ (m : ℝ) ^ (o m) := hf m
    _ ≤ (m : ℝ) ^ δ :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ m)) (hM m hMm)
    _ ≤ (P.card : ℝ) ^ δ := Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hm) hδ.le

end MathlibExt.Geometry.ErdosProblem92Wanted

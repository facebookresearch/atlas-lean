/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Weighted efficiency and weighted cost

Reciprocal-weight path lengths (`pathLength`), weighted global efficiency
(`weightedGlobalEfficiency`) and weighted cost (`weightedCost`) of a fully weighted
undirected network on at least two vertices, with the proof that efficiency equals cost when
the off-diagonal weights lie in `(0, 1]` and are within a factor of two of each other
(`weightedGlobalEfficiency_eq_weightedCost`; symmetry is not needed). Both quantities are means over
ordered pairs of distinct vertices, and the distances are the attained minima of the
reciprocal-weight path lengths. Every dart contributes at least `1 / (2 * w i j)`, so a path
of two or more darts is no shorter than the direct edge, while a one-dart path is the direct
edge; hence the direct edge attains the minimum `1 / w i j` (`isLeast_pathLength`), each
distance is that reciprocal weight, and the two means agree.

Source: C. E. Ginestet, T. E. Nichols, E. T. Bullmore and A. Simmons,
"Brain network analysis: separating cost from topology using cost-integration",
PLoS ONE 6(7) (2011), e21570, Proposition 2,
https://doi.org/10.1371/journal.pone.0021570.
-/

@[expose] public section

namespace WantedExt.Biology.WeightedEfficiencyWanted

open scoped BigOperators

/-- The length of a path in the complete graph, with edge lengths reciprocal to weights. -/
noncomputable def pathLength {V : Type*} (w : V → V → ℝ) {i j : V}
    (p : (⊤ : SimpleGraph V).Path i j) : ℝ :=
  (p.val.darts.map fun e => 1 / w e.fst e.snd).sum

/-- The global efficiency of a distance function $d$ on a finite set of $N_V$ vertices: the mean
of $1/d(i, j)$ over the $N_V(N_V - 1)$ ordered pairs of distinct vertices,
$E = \frac{1}{N_V(N_V - 1)} \sum_{i \ne j} 1/d(i, j)$, where a pair with $d(i, j) = 0$
contributes $0$ and $E = 0$ when $N_V \le 1$. With $d$ the shortest-path distances for edge
lengths $1/w(i, j)$, this is the weighted global efficiency. -/
noncomputable def weightedGlobalEfficiency {V : Type*} [Fintype V] [DecidableEq V]
    (d : V → V → ℝ) : ℝ :=
  (∑ e ∈ (Finset.univ : Finset V).offDiag, 1 / d e.1 e.2) /
    ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1))

/-- The weighted cost of weights $w(i, j)$ on a finite set of $N_V$ vertices: the mean of
$w(i, j)$ over the $N_V(N_V - 1)$ ordered pairs of distinct vertices,
$K_W = \frac{1}{N_V(N_V - 1)} \sum_{i \ne j} w(i, j)$, taken to be $0$ when $N_V \le 1$. -/
noncomputable def weightedCost {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → V → ℝ) : ℝ :=
  (∑ e ∈ (Finset.univ : Finset V).offDiag, w e.1 e.2) /
    ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1))

private theorem one_div_le_pathLength {V : Type*} (w : V → V → ℝ) (i j : V)
    (hweights : ∀ i j, i ≠ j → 0 < w i j ∧ w i j ≤ 1)
    (hfactor : ∀ i j u v, i ≠ j → u ≠ v → w i j ≤ 2 * w u v)
    (hij : i ≠ j) (p : (⊤ : SimpleGraph V).Path i j) :
    1 / w i j ≤ pathLength w p := by
  have hwpos : 0 < w i j := (hweights i j hij).1
  have hwne : w i j ≠ 0 := ne_of_gt hwpos
  by_cases hlen0 : p.val.length = 0
  · exact absurd (SimpleGraph.Walk.eq_of_length_eq_zero hlen0) hij
  by_cases hlen1 : p.val.length = 1
  · have hadj : (⊤ : SimpleGraph V).Adj i j :=
      SimpleGraph.Walk.adj_of_length_eq_one hlen1
    have heq : p.val = hadj.toWalk :=
      SimpleGraph.Walk.eq_of_length_le_one hlen1.le
        (SimpleGraph.Adj.length_toWalk hadj).le
    have hpath : pathLength w p = 1 / w i j := by
      unfold pathLength
      rw [heq, SimpleGraph.Adj.darts_toWalk]
      simp
    rw [hpath]
  · have hlen2 : 2 ≤ p.val.length := by omega
    have hmem : ∀ x ∈ p.val.darts.map (fun e => 1 / w e.fst e.snd),
        1 / (2 * w i j) ≤ x := by
      intro x hx
      obtain ⟨e, -, rfl⟩ := List.mem_map.mp hx
      exact one_div_le_one_div_of_le (hweights _ _ e.fst_ne_snd).1
        (hfactor _ _ _ _ e.fst_ne_snd hij)
    have hsum := List.length_nsmul_le_sum _ _ hmem
    rw [List.length_map, SimpleGraph.Walk.length_darts, nsmul_eq_mul] at hsum
    have hk : (2 : ℝ) ≤ (p.val.length : ℝ) := by exact_mod_cast hlen2
    have hc : (0 : ℝ) ≤ 1 / (2 * w i j) :=
      one_div_nonneg.mpr (mul_nonneg zero_le_two hwpos.le)
    have h2c : 2 * (1 / (2 * w i j)) ≤ (p.val.length : ℝ) * (1 / (2 * w i j)) :=
      mul_le_mul_of_nonneg_right hk hc
    have h2ceq : 2 * (1 / (2 * w i j)) = 1 / w i j := by
      have h2w : (2 : ℝ) * w i j ≠ 0 := mul_ne_zero two_ne_zero hwne
      field_simp
    unfold pathLength
    linarith

/-- For off-diagonal weights in `(0, 1]` with every off-diagonal weight at most twice every
other off-diagonal weight, the direct edge attains the minimum reciprocal-weight path length:
`1 / w i j` is the least element of the path lengths between any two distinct vertices. -/
private theorem isLeast_pathLength {V : Type*} (w : V → V → ℝ)
    (hweights : ∀ i j, i ≠ j → 0 < w i j ∧ w i j ≤ 1)
    (hfactor : ∀ i j u v, i ≠ j → u ≠ v → w i j ≤ 2 * w u v)
    (i j : V) (hij : i ≠ j) :
    IsLeast (Set.range (pathLength w : (⊤ : SimpleGraph V).Path i j → ℝ)) (1 / w i j) := by
  have hdir : pathLength w
      (SimpleGraph.Path.singleton ((SimpleGraph.top_adj i j).mpr hij)) = 1 / w i j := by
    unfold pathLength
    rw [SimpleGraph.Path.singleton_coe, SimpleGraph.Walk.darts_cons,
      SimpleGraph.Walk.darts_nil]
    simp
  refine ⟨⟨_, hdir⟩, ?_⟩
  intro x hx
  obtain ⟨p, rfl⟩ := hx
  exact one_div_le_pathLength w i j hweights hfactor hij p

private theorem dist_eq_inv_weight {V : Type*} (w d : V → V → ℝ)
    (hweights : ∀ i j, i ≠ j → 0 < w i j ∧ w i j ≤ 1)
    (hdist : ∀ i j, i ≠ j →
      IsLeast (Set.range (pathLength w : (⊤ : SimpleGraph V).Path i j → ℝ)) (d i j))
    (hfactor : ∀ i j u v, i ≠ j → u ≠ v → w i j ≤ 2 * w u v)
    (i j : V) (hij : i ≠ j) : d i j = 1 / w i j := by
  exact (hdist i j hij).unique (isLeast_pathLength w hweights hfactor i j hij)

/-- In a finite fully weighted network on at least two vertices, with off-diagonal weights in
`(0, 1]` (symmetry `w i j = w j i` is not needed here), weighted global efficiency equals
weighted cost when the minimum weight is at least half the maximum. The factor-of-two condition
is expressed equivalently as every off-diagonal weight being at most twice every other
off-diagonal weight. The distances `d` are the attained minima of reciprocal-weight path lengths.
Both quantities sum over ordered distinct pairs, with denominator `N_V * (N_V - 1)`; diagonal
weights are unrestricted. The hypothesis `hcard : 2 ≤ Fintype.card V` keeps the denominator
`N_V * (N_V - 1)` nonzero.

Source: C. E. Ginestet, T. E. Nichols, E. T. Bullmore and A. Simmons,
"Brain network analysis: separating cost from topology using cost-integration",
PLoS ONE 6(7) (2011), e21570, Proposition 2,
https://doi.org/10.1371/journal.pone.0021570. -/
public theorem weightedGlobalEfficiency_eq_weightedCost
    (V : Type*) [Fintype V] [DecidableEq V]
    (hcard : 2 ≤ Fintype.card V) (w d : V → V → ℝ)
    (hweights : ∀ i j, i ≠ j → 0 < w i j ∧ w i j ≤ 1)
    (hdist : ∀ i j, i ≠ j →
      IsLeast (Set.range (pathLength w : (⊤ : SimpleGraph V).Path i j → ℝ)) (d i j))
    (hfactor : ∀ i j u v, i ≠ j → u ≠ v → w i j ≤ 2 * w u v) :
    weightedGlobalEfficiency d = weightedCost w := by
  have _ := hcard
  have hsum : (∑ e ∈ (Finset.univ : Finset V).offDiag, 1 / d e.1 e.2)
      = ∑ e ∈ (Finset.univ : Finset V).offDiag, w e.1 e.2 := by
    apply Finset.sum_congr rfl
    intro e he
    have hne : e.1 ≠ e.2 := (Finset.mem_offDiag.mp he).2.2
    rw [dist_eq_inv_weight w d hweights hdist hfactor e.1 e.2 hne, one_div_one_div]
  unfold weightedGlobalEfficiency weightedCost
  rw [hsum]

end WantedExt.Biology.WeightedEfficiencyWanted

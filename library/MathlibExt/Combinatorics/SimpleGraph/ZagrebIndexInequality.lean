/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hansen–Vukičević Zagreb index inequality

For every finite simple graph of maximum degree at most $4$, the first Zagreb index per vertex
is at most the second Zagreb index per edge, $M_1/n \le M_2/m$. Equality holds for regular
graphs and for semiregular bipartite graphs, and the inequality fails for $K_{1,5} \cup K_3$.

## Main definitions and results

* `SimpleGraph.zagrebFirstIndex`: the first Zagreb index $M_1(G) = \sum_v d_v^2$.
* `SimpleGraph.zagrebSecondIndex`: the second Zagreb index $M_2(G) = \sum_{uv \in E(G)} d_u d_v$.
* `SimpleGraph.starK15UnionTriangleGraph`: the disjoint union $K_{1,5} \cup K_3$ on `Fin 9`.
* `SimpleGraph.zagrebFirstIndex_div_le_zagrebSecondIndex_div_of_degree_le_four`: $M_1/n \le M_2/m$
  when every vertex of $G$ has degree at most $4$ ($n \ge 1$, $m \ge 1$).
* `SimpleGraph.zagrebFirstIndex_div_eq_zagrebSecondIndex_div_of_isRegularOfDegree`: equality for
  $d$-regular graphs (without requiring $d \le 4$).
* `SimpleGraph.zagrebFirstIndex_div_eq_zagrebSecondIndex_div_of_semiregular_bipartite`: equality
  for semiregular bipartite graphs (without requiring $a, b \le 4$).
* `SimpleGraph.zagrebSecondIndex_div_lt_zagrebFirstIndex_div_starK15UnionTriangleGraph`:
  computes $M_1 = 42$, $M_2 = 37$, $m = 8$, $\exists v,\, 4 < \deg(v)$ (witnessed by
  $\deg(0) = 5$), and $M_2/m < M_1/9$ for $K_{1,5} \cup K_3$.
-/

@[expose] public section

namespace SimpleGraph

/-- **First Zagreb index.** For a finite simple graph $G$ on vertex type $V$ with vertex degrees
$d_v$, the first Zagreb index $M_1(G) = \sum_v d_v^2$.

Source: B. Liu and Z. You, *A survey on comparing Zagreb indices*, MATCH Communications in
Mathematical and in Computer Chemistry 65 (2011) 581–593 (p. 581); S. Stevanović, *On a relation
between the Zagreb indices*, Croatica Chemica Acta 84(1) (2011) 17–19,
https://doi.org/10.5562/cca1579 (p. 17). -/
def zagrebFirstIndex {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  ∑ v : V, G.degree v ^ 2

/-- **Second Zagreb index.** For a finite simple graph $G$ on vertex type $V$ with vertex degrees
$d_v$, the second Zagreb index $M_2(G) = \sum_{uv \in E(G)} d_u d_v$, each edge counted once.

Source: B. Liu and Z. You, *A survey on comparing Zagreb indices*, MATCH Communications in
Mathematical and in Computer Chemistry 65 (2011) 581–593 (p. 581); S. Stevanović, *On a relation
between the Zagreb indices*, Croatica Chemica Acta 84(1) (2011) 17–19,
https://doi.org/10.5562/cca1579 (p. 17). -/
def zagrebSecondIndex {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℕ :=
  ∑ e ∈ G.edgeFinset,
    Sym2.lift ⟨fun u v ↦ G.degree u * G.degree v, fun _ _ ↦ Nat.mul_comm _ _⟩ e

/-- **Disjoint union of the star $K_{1,5}$ and the triangle $K_3$.** The graph on the nine
vertices $0, \dots, 8$ in which vertex $0$ is adjacent to each of $1, \dots, 5$, the vertices
$6$, $7$ and $8$ are pairwise adjacent, and there are no other edges.

Source: S. Stevanović, *On a relation between the Zagreb indices*, Croatica Chemica Acta 84(1)
(2011) 17–19, https://doi.org/10.5562/cca1579 (p. 18, which attributes this graph to P. Hansen
and D. Vukičević). -/
def starK15UnionTriangleGraph : SimpleGraph (Fin 9) :=
  SimpleGraph.fromRel fun u v : Fin 9 ↦
    (u.val = 0 ∧ 1 ≤ v.val ∧ v.val ≤ 5) ∨ (6 ≤ u.val ∧ 6 ≤ v.val)

/-- Adjacency in `starK15UnionTriangleGraph` is decidable. -/
instance instDecidableRelStarK15UnionTriangleGraphAdj :
    DecidableRel starK15UnionTriangleGraph.Adj :=
  inferInstanceAs <| DecidableRel (SimpleGraph.fromRel fun u v : Fin 9 ↦
    (u.val = 0 ∧ 1 ≤ v.val ∧ v.val ≤ 5) ∨ (6 ≤ u.val ∧ 6 ≤ v.val)).Adj

section Helpers

private lemma sum_adj_const_one {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V) :
    (∑ v : V, if G.Adj u v then (1 : ℝ) else 0) = (G.degree u : ℝ) := by
  calc (∑ v : V, if G.Adj u v then (1 : ℝ) else 0)
      = ∑ _v ∈ G.neighborFinset u, (1 : ℝ) := by
        rw [← Finset.sum_filter]
        congr 1
        ext v
        simp [G.mem_neighborFinset]
    _ = (G.degree u : ℝ) := by
        simp [G.card_neighborFinset_eq_degree]

private lemma two_mul_zagrebSecondIndex_eq_sum_adj {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * G.zagrebSecondIndex =
      ∑ u : V, ∑ v : V, if G.Adj u v then G.degree u * G.degree v else 0 := by
  classical
  let w : Sym2 V → ℕ :=
    Sym2.lift ⟨fun u v ↦ G.degree u * G.degree v, fun _ _ ↦ Nat.mul_comm _ _⟩
  have hmaps : ∀ d ∈ (Finset.univ : Finset G.Dart), d.edge ∈ G.edgeFinset := fun d _ ↦
    G.mem_edgeFinset.mpr d.edge_mem
  have hfib := Finset.sum_fiberwise_of_maps_to hmaps (fun d : G.Dart ↦ w d.edge)
  have h2m2 : 2 * G.zagrebSecondIndex = ∑ d : G.Dart, w d.edge := by
    rw [← hfib]
    unfold zagrebSecondIndex
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have hcongr : (∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.edge = e), w d.edge) =
        ∑ _d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.edge = e), w e :=
      Finset.sum_congr rfl fun d hd ↦ by rw [(Finset.mem_filter.mp hd).2]
    rw [hcongr, Finset.sum_const, smul_eq_mul,
      G.dart_edge_fiber_card e (G.mem_edgeFinset.mp he)]
  rw [h2m2]
  have hprod :
      (∑ u : V, ∑ v : V, if G.Adj u v then G.degree u * G.degree v else 0) =
        ∑ p ∈ Finset.univ.filter (fun p : V × V ↦ G.Adj p.1 p.2),
          G.degree p.1 * G.degree p.2 := by
    rw [← Fintype.sum_prod_type', Finset.sum_filter]
  rw [hprod]
  refine Finset.sum_bij' (fun d _ ↦ (d.fst, d.snd))
    (fun p hp ↦ ⟨p, (Finset.mem_filter.mp hp).2⟩) ?_ ?_ ?_ ?_ ?_
  · intro d _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, d.adj⟩
  · intro p _
    exact Finset.mem_univ _
  · intro d _
    rfl
  · intro p _
    rfl
  · intro d _
    rfl

private lemma two_mul_zagrebSecondIndex_real {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * (G.zagrebSecondIndex : ℝ) =
      ∑ u : V, ∑ v : V, if G.Adj u v then (G.degree u : ℝ) * G.degree v else 0 := by
  have h : ((2 * G.zagrebSecondIndex : ℕ) : ℝ) =
      ((∑ u : V, ∑ v : V, if G.Adj u v then G.degree u * G.degree v else 0 : ℕ) : ℝ) := by
    exact_mod_cast two_mul_zagrebSecondIndex_eq_sum_adj G
  push_cast at h ⊢
  exact h

private lemma sum_adj_eq_sum_lt_add_nat {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (g : V → V → ℕ) :
    (∑ u : V, ∑ v : V, if G.Adj u v then g u v else 0) =
      ∑ u : V, ∑ v : V, if u < v ∧ G.Adj u v then g u v + g v u else 0 := by
  have hpoint : ∀ u v : V,
      (if G.Adj u v then g u v else 0) =
        (if u < v ∧ G.Adj u v then g u v else 0) +
          (if v < u ∧ G.Adj u v then g u v else 0) := by
    intro u v
    by_cases hadj : G.Adj u v
    · rcases lt_or_gt_of_ne (G.ne_of_adj hadj) with huv | huv
      · simp [hadj, huv, not_lt.mpr huv.le]
      · simp [hadj, huv, not_lt.mpr huv.le]
    · simp [hadj]
  have hrhs :
      (∑ u : V, ∑ v : V, if u < v ∧ G.Adj u v then g u v + g v u else 0) =
        (∑ u : V, ∑ v : V, if u < v ∧ G.Adj u v then g u v else 0) +
          ∑ u : V, ∑ v : V, if u < v ∧ G.Adj u v then g v u else 0 := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs <;> ring
  simp_rw [hpoint, Finset.sum_add_distrib, hrhs]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
  simp only [G.adj_comm]

/- Monotonicity of `1 / a + 1 / b` vs `a * b` on `{1, 2, 3, 4}²`, written in `ℕ`. -/
private lemma mul_add_le_of_mul_lt_of_le_four_aux {a b c d : ℕ}
    (ha1 : 1 ≤ a) (hab : a ≤ b) (hb4 : b ≤ 4)
    (hc1 : 1 ≤ c) (hcd : c ≤ d) (hd4 : d ≤ 4) (hlt : a * b < c * d) :
    (c + d) * (a * b) ≤ (a + b) * (c * d) := by
  have ha : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
  rcases ha with rfl | rfl | rfl | rfl
  · by_cases hc : c = 1
    · subst hc
      nlinarith
    · have hc2 : 2 ≤ c := by omega
      have hd2 : 2 ≤ d := by omega
      have hcd' : c + d ≤ c * d := by nlinarith
      nlinarith
  · have hc2 : 2 ≤ c := by nlinarith
    by_cases hc : c = 2
    · subst hc
      nlinarith
    · have hc' : c = 3 ∨ c = 4 := by omega
      have hd' : d = 3 ∨ d = 4 := by omega
      rcases hc' with rfl | rfl <;> rcases hd' with rfl | rfl <;> nlinarith
  · have hb' : b = 3 ∨ b = 4 := by omega
    have hc' : c = 3 ∨ c = 4 := by
      have : 3 ≤ c := by nlinarith
      omega
    have hd' : d = 3 ∨ d = 4 := by omega
    rcases hb' with rfl | rfl <;> rcases hc' with rfl | rfl <;>
      rcases hd' with rfl | rfl <;> omega
  · exfalso
    nlinarith

private lemma mul_add_le_of_mul_lt_of_le_four {a b c d : ℕ}
    (ha1 : 1 ≤ a) (ha4 : a ≤ 4) (hb1 : 1 ≤ b) (hb4 : b ≤ 4)
    (hc1 : 1 ≤ c) (hc4 : c ≤ 4) (hd1 : 1 ≤ d) (hd4 : d ≤ 4) (hlt : a * b < c * d) :
    (c + d) * (a * b) ≤ (a + b) * (c * d) := by
  rcases le_total a b with hab | hab <;> rcases le_total c d with hcd | hcd
  · exact mul_add_le_of_mul_lt_of_le_four_aux ha1 hab hb4 hc1 hcd hd4 hlt
  · simpa only [add_comm c d, mul_comm c d] using
      mul_add_le_of_mul_lt_of_le_four_aux ha1 hab hb4 hd1 hcd hc4 (by nlinarith)
  · simpa only [add_comm a b, mul_comm a b] using
      mul_add_le_of_mul_lt_of_le_four_aux hb1 hab ha4 hc1 hcd hd4 (by nlinarith)
  · simpa only [add_comm a b, mul_comm a b, add_comm c d, mul_comm c d] using
      mul_add_le_of_mul_lt_of_le_four_aux hb1 hab ha4 hd1 hcd hc4 (by nlinarith)

private lemma inv_add_inv_le_of_mul_lt {a b c d : ℕ}
    (ha1 : 1 ≤ a) (ha4 : a ≤ 4) (hb1 : 1 ≤ b) (hb4 : b ≤ 4)
    (hc1 : 1 ≤ c) (hc4 : c ≤ 4) (hd1 : 1 ≤ d) (hd4 : d ≤ 4) (hlt : a * b < c * d) :
    ((c : ℝ)⁻¹ + (d : ℝ)⁻¹) ≤ ((a : ℝ)⁻¹ + (b : ℝ)⁻¹) := by
  have ha0 : (0 : ℝ) < a := Nat.cast_pos.mpr ha1
  have hb0 : (0 : ℝ) < b := Nat.cast_pos.mpr hb1
  have hc0 : (0 : ℝ) < c := Nat.cast_pos.mpr hc1
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
  have h1 : ((c : ℝ)⁻¹ + (d : ℝ)⁻¹) = (c + d : ℝ) / ((c : ℝ) * d) := by
    field_simp
    ring
  have h2 : ((a : ℝ)⁻¹ + (b : ℝ)⁻¹) = (a + b : ℝ) / ((a : ℝ) * b) := by
    field_simp
    ring
  rw [h1, h2, div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast mul_add_le_of_mul_lt_of_le_four ha1 ha4 hb1 hb4 hc1 hc4 hd1 hd4 hlt

private lemma edge_pair_nonneg {a b c d : ℕ}
    (ha1 : 1 ≤ a) (ha4 : a ≤ 4) (hb1 : 1 ≤ b) (hb4 : b ≤ 4)
    (hc1 : 1 ≤ c) (hc4 : c ≤ 4) (hd1 : 1 ≤ d) (hd4 : d ≤ 4) :
    0 ≤ (((a : ℝ)⁻¹ + (b : ℝ)⁻¹) - ((c : ℝ)⁻¹ + (d : ℝ)⁻¹)) *
      ((c : ℝ) * d - (a : ℝ) * b) := by
  rcases lt_trichotomy (a * b) (c * d) with hlt | heq | hgt
  · have hle := inv_add_inv_le_of_mul_lt ha1 ha4 hb1 hb4 hc1 hc4 hd1 hd4 hlt
    have hlt' : (a : ℝ) * b ≤ (c : ℝ) * d := by exact_mod_cast hlt.le
    exact mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr hlt')
  · have heq' : (a : ℝ) * b = (c : ℝ) * d := by exact_mod_cast heq
    rw [heq', sub_self, mul_zero]
  · have hle := inv_add_inv_le_of_mul_lt hc1 hc4 hd1 hd4 ha1 ha4 hb1 hb4 hgt
    have hgt' : (c : ℝ) * d ≤ (a : ℝ) * b := by exact_mod_cast hgt.le
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle) (sub_nonpos.mpr hgt')

private lemma sum_adj_diff_prod_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (a b : V → V → ℝ) :
    (∑ u₁ : V, ∑ v₁ : V, if G.Adj u₁ v₁ then
      ∑ u₂ : V, ∑ v₂ : V, if G.Adj u₂ v₂ then
        (a u₁ v₁ - a u₂ v₂) * (b u₂ v₂ - b u₁ v₁) else 0 else 0) =
      2 * ((∑ u : V, ∑ v : V, if G.Adj u v then a u v else 0) *
          (∑ u : V, ∑ v : V, if G.Adj u v then b u v else 0) -
        (∑ u : V, ∑ v : V, if G.Adj u v then (1 : ℝ) else 0) *
          (∑ u : V, ∑ v : V, if G.Adj u v then a u v * b u v else 0)) := by
  have hm_sum : ∀ (c : ℝ) (f : V → V → ℝ),
      (∑ u₂ : V, ∑ v₂ : V, if G.Adj u₂ v₂ then c * f u₂ v₂ else 0) =
      c * ∑ u₂ : V, ∑ v₂ : V, if G.Adj u₂ v₂ then f u₂ v₂ else 0 := by
    intro c f
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u₂ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v₂ _ ↦ ?_
    split_ifs <;> ring
  have h1 : ∀ u₁ v₁ : V,
      (∑ u₂ : V, ∑ v₂ : V, if G.Adj u₂ v₂ then
        (a u₁ v₁ - a u₂ v₂) * (b u₂ v₂ - b u₁ v₁) else 0) =
      a u₁ v₁ * (∑ u₂ : V, ∑ v₂ : V, if G.Adj u₂ v₂ then b u₂ v₂ else 0) +
      b u₁ v₁ * (∑ u₂ : V, ∑ v₂ : V, if G.Adj u₂ v₂ then a u₂ v₂ else 0) -
      (a u₁ v₁ * b u₁ v₁) *
        (∑ u₂ : V, ∑ v₂ : V, if G.Adj u₂ v₂ then (1 : ℝ) else 0) -
      (∑ u₂ : V, ∑ v₂ : V,
        if G.Adj u₂ v₂ then a u₂ v₂ * b u₂ v₂ else 0) := by
    intro u₁ v₁
    have hexp : ∀ u₂ v₂ : V,
        (if G.Adj u₂ v₂ then (a u₁ v₁ - a u₂ v₂) * (b u₂ v₂ - b u₁ v₁) else 0) =
        (if G.Adj u₂ v₂ then a u₁ v₁ * b u₂ v₂ else 0) +
        (if G.Adj u₂ v₂ then b u₁ v₁ * a u₂ v₂ else 0) -
        (if G.Adj u₂ v₂ then (a u₁ v₁ * b u₁ v₁) * 1 else 0) -
        (if G.Adj u₂ v₂ then a u₂ v₂ * b u₂ v₂ else 0) := by
      intro u₂ v₂
      split_ifs <;> ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← hm_sum]
  set Sa := ∑ u : V, ∑ v : V, if G.Adj u v then a u v else 0
  set Sb := ∑ u : V, ∑ v : V, if G.Adj u v then b u v else 0
  set S1 := ∑ u : V, ∑ v : V, if G.Adj u v then (1 : ℝ) else 0
  set Sab := ∑ u : V, ∑ v : V, if G.Adj u v then a u v * b u v else 0
  have h2 : (∑ u₁ : V, ∑ v₁ : V, if G.Adj u₁ v₁ then
      a u₁ v₁ * Sb + b u₁ v₁ * Sa - (a u₁ v₁ * b u₁ v₁) * S1 - Sab else 0) =
      Sa * Sb + Sb * Sa - Sab * S1 - S1 * Sab := by
    have hc : ∀ (f : V → V → ℝ) (k : ℝ),
        (∑ u₁ : V, ∑ v₁ : V, if G.Adj u₁ v₁ then f u₁ v₁ * k else 0) =
        (∑ u₁ : V, ∑ v₁ : V, if G.Adj u₁ v₁ then f u₁ v₁ else 0) * k := by
      intro f k
      simp_rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u₁ _ ↦ Finset.sum_congr rfl fun v₁ _ ↦ ?_
      split_ifs <;> ring
    have ha' : (∑ u₁ : V, ∑ v₁ : V, if G.Adj u₁ v₁ then
          a u₁ v₁ * Sb + b u₁ v₁ * Sa - (a u₁ v₁ * b u₁ v₁) * S1 - Sab else 0) =
        (∑ u₁ : V, ∑ v₁ : V, if G.Adj u₁ v₁ then a u₁ v₁ * Sb else 0) +
        (∑ u₁ : V, ∑ v₁ : V, if G.Adj u₁ v₁ then b u₁ v₁ * Sa else 0) -
        (∑ u₁ : V, ∑ v₁ : V,
          if G.Adj u₁ v₁ then (a u₁ v₁ * b u₁ v₁) * S1 else 0) -
        (∑ u₁ : V, ∑ v₁ : V, if G.Adj u₁ v₁ then (1 : ℝ) * Sab else 0) := by
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u₁ _ ↦
        Finset.sum_congr rfl fun v₁ _ ↦ ?_
      split_ifs <;> ring
    rw [ha', hc a Sb, hc b Sa]
    rw [hc (fun u v ↦ a u v * b u v) S1, hc (fun _ _ ↦ 1) Sab]
  calc (∑ u₁ : V, ∑ v₁ : V, if G.Adj u₁ v₁ then
        ∑ u₂ : V, ∑ v₂ : V, if G.Adj u₂ v₂ then
          (a u₁ v₁ - a u₂ v₂) * (b u₂ v₂ - b u₁ v₁) else 0 else 0)
      = ∑ u₁ : V, ∑ v₁ : V, if G.Adj u₁ v₁ then
          a u₁ v₁ * Sb + b u₁ v₁ * Sa - (a u₁ v₁ * b u₁ v₁) * S1 - Sab else 0 := by
        refine Finset.sum_congr rfl fun u₁ _ ↦ Finset.sum_congr rfl fun v₁ _ ↦ ?_
        split_ifs
        · exact h1 u₁ v₁
        · rfl
    _ = Sa * Sb + Sb * Sa - Sab * S1 - S1 * Sab := h2
    _ = 2 * (Sa * Sb - S1 * Sab) := by ring

end Helpers

/-- Express `zagrebSecondIndex` via an ordered vertex sum `u < v` when `V` has a linear order. -/
theorem zagrebSecondIndex_eq_sum_lt {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.zagrebSecondIndex =
      ∑ u : V, ∑ v : V, if u < v ∧ G.Adj u v then G.degree u * G.degree v else 0 := by
  have h1 := two_mul_zagrebSecondIndex_eq_sum_adj G
  have h2 := sum_adj_eq_sum_lt_add_nat G (fun u v ↦ G.degree u * G.degree v)
  have h3 :
      (∑ u : V, ∑ v : V,
          if u < v ∧ G.Adj u v then G.degree u * G.degree v + G.degree v * G.degree u else 0) =
        2 * ∑ u : V, ∑ v : V, if u < v ∧ G.Adj u v then G.degree u * G.degree v else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs <;> ring
  omega

/-- **Hansen–Vukičević Zagreb index inequality for chemical graphs.** Let $G$ be a finite simple
graph on $n = |V| \ge 1$ vertices with $m \ge 1$ edges and vertex degrees $d_v$. If $G$ is a
chemical graph, that is $d_v \le 4$ for every vertex $v$, then

$$\frac{M_1(G)}{n} \le \frac{M_2(G)}{m},$$

as real numbers, where $M_1 = \sum_v d_v^2$ and $M_2 = \sum_{uv \in E(G)} d_u d_v$. The
statement allows isolated vertices and several connected components.

Source: B. Liu and Z. You, *A survey on comparing Zagreb indices*, MATCH Communications in
Mathematical and in Computer Chemistry 65 (2011) 581–593 (Theorem 2.1, p. 582), which states
the inequality $M_1(G)/n \le M_2(G)/m$ for all chemical graphs, crediting P. Hansen and
D. Vukičević (2007); S. Stevanović, *On a relation between the Zagreb indices*, Croatica Chemica
Acta 84(1) (2011) 17–19, https://doi.org/10.5562/cca1579 (p. 17), whose Conjecture 1,
equation (1) prints the denominators swapped ($M_1/m \le M_2/n$, for connected graphs) while its
later equations and counterexample use the intended normalization $M_1/n \le M_2/m$ and report
the chemical-graph case proved. The statement above, like Liu and You's, has no connectivity
hypothesis. -/
public theorem zagrebFirstIndex_div_le_zagrebSecondIndex_div_of_degree_le_four
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 1 ≤ Fintype.card V) (hm : 1 ≤ G.edgeFinset.card)
    (hchem : ∀ v : V, G.degree v ≤ 4) :
    (G.zagrebFirstIndex : ℝ) / Fintype.card V ≤
      (G.zagrebSecondIndex : ℝ) / G.edgeFinset.card := by
  have hn0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast hn
  have hm0 : (0 : ℝ) < G.edgeFinset.card := by exact_mod_cast hm
  rw [div_le_div_iff₀ hn0 hm0]
  let a : V → V → ℝ := fun u v ↦ (G.degree u : ℝ)⁻¹ + (G.degree v : ℝ)⁻¹
  let b : V → V → ℝ := fun u v ↦ (G.degree u : ℝ) * G.degree v
  have hadjPos : ∀ {u v : V}, G.Adj u v → 1 ≤ G.degree u ∧ 1 ≤ G.degree v :=
    fun {u v} huv ↦
      ⟨Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr huv⟩,
        Finset.card_pos.mpr ⟨u, (G.mem_neighborFinset v u).mpr huv.symm⟩⟩
  have hnonneg : 0 ≤ ∑ u₁ : V, ∑ v₁ : V, if G.Adj u₁ v₁ then
      ∑ u₂ : V, ∑ v₂ : V, if G.Adj u₂ v₂ then
        (a u₁ v₁ - a u₂ v₂) * (b u₂ v₂ - b u₁ v₁) else 0 else 0 := by
    refine Finset.sum_nonneg fun u₁ _ ↦ Finset.sum_nonneg fun v₁ _ ↦ ?_
    split_ifs with h₁
    · refine Finset.sum_nonneg fun u₂ _ ↦ Finset.sum_nonneg fun v₂ _ ↦ ?_
      split_ifs with h₂
      · obtain ⟨hu₁, hv₁⟩ := hadjPos h₁
        obtain ⟨hu₂, hv₂⟩ := hadjPos h₂
        exact edge_pair_nonneg hu₁ (hchem u₁) hv₁ (hchem v₁)
          hu₂ (hchem u₂) hv₂ (hchem v₂)
      · exact le_rfl
    · exact le_rfl
  rw [sum_adj_diff_prod_eq] at hnonneg
  have hS1 : (∑ u : V, ∑ v : V, if G.Adj u v then (1 : ℝ) else 0) =
      2 * (G.edgeFinset.card : ℝ) := by
    simp_rw [sum_adj_const_one]
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have hSa_single : ∀ (f : V → ℝ),
      (∑ u : V, ∑ v : V, if G.Adj u v then f u else 0) =
        ∑ u : V, f u * (G.degree u : ℝ) := by
    intro f
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hsum : (∑ v : V, if G.Adj u v then f u else 0) =
        f u * ∑ v : V, if G.Adj u v then (1 : ℝ) else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      split_ifs <;> ring
    rw [hsum, sum_adj_const_one]
  have hSa : (∑ u : V, ∑ v : V, if G.Adj u v then a u v else 0) =
      2 * ∑ u : V, if 0 < G.degree u then (1 : ℝ) else 0 := by
    have hsplit : (∑ u : V, ∑ v : V, if G.Adj u v then a u v else 0) =
        (∑ u : V, ∑ v : V, if G.Adj u v then (G.degree u : ℝ)⁻¹ else 0) +
          ∑ u : V, ∑ v : V, if G.Adj u v then (G.degree v : ℝ)⁻¹ else 0 := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      dsimp only [a]
      split_ifs <;> ring
    have hcomm : (∑ u : V, ∑ v : V, if G.Adj u v then (G.degree v : ℝ)⁻¹ else 0) =
        ∑ u : V, ∑ v : V, if G.Adj u v then (G.degree u : ℝ)⁻¹ else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
      simp only [G.adj_comm]
    rw [hsplit, hcomm, hSa_single (fun u ↦ (G.degree u : ℝ)⁻¹)]
    have hpos : (∑ u : V, (G.degree u : ℝ)⁻¹ * G.degree u) =
        ∑ u : V, if 0 < G.degree u then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      by_cases h0 : 0 < G.degree u
      · have hne : (G.degree u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h0.ne'
        simp [h0, inv_mul_cancel₀ hne]
      · have hz : G.degree u = 0 := Nat.eq_zero_of_not_pos h0
        simp [hz]
    rw [hpos, two_mul]
  have hSab : (∑ u : V, ∑ v : V, if G.Adj u v then a u v * b u v else 0) =
      2 * (G.zagrebFirstIndex : ℝ) := by
    have hpt : (∑ u : V, ∑ v : V, if G.Adj u v then a u v * b u v else 0) =
        (∑ u : V, ∑ v : V, if G.Adj u v then (G.degree u : ℝ) else 0) +
          ∑ u : V, ∑ v : V, if G.Adj u v then (G.degree v : ℝ) else 0 := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      split_ifs with huv
      · obtain ⟨hu1, hv1⟩ := hadjPos huv
        have hu0 : (G.degree u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hv0 : (G.degree v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        dsimp only [a, b]
        field_simp
        ring
      · simp
    have hcomm : (∑ u : V, ∑ v : V, if G.Adj u v then (G.degree v : ℝ) else 0) =
        ∑ u : V, ∑ v : V, if G.Adj u v then (G.degree u : ℝ) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
      simp only [G.adj_comm]
    have hM1 : (∑ u : V, (G.degree u : ℝ) * G.degree u) = (G.zagrebFirstIndex : ℝ) := by
      unfold zagrebFirstIndex
      push_cast
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      ring
    rw [hpt, hcomm, hSa_single (fun u ↦ (G.degree u : ℝ)), hM1, two_mul]
  have hnPos : (∑ u : V, if 0 < G.degree u then (1 : ℝ) else 0) ≤ Fintype.card V := by
    calc (∑ u : V, if 0 < G.degree u then (1 : ℝ) else 0)
        ≤ ∑ _u : V, (1 : ℝ) := Finset.sum_le_sum fun u _ ↦ by split_ifs <;> norm_num
      _ = Fintype.card V := by simp
  have hm2 : (0 : ℝ) ≤ G.zagrebSecondIndex := Nat.cast_nonneg _
  rw [hSa, ← two_mul_zagrebSecondIndex_real, hS1, hSab] at hnonneg
  nlinarith

/-- **Equality for regular graphs.** If a finite simple graph $G$ on $n = |V| \ge 1$ vertices with
$m \ge 1$ edges is $d$-regular, then $M_1(G)/n = M_2(G)/m$. The statement has no bound on $d$.

Source: B. Liu and Z. You, *A survey on comparing Zagreb indices*, MATCH Communications in
Mathematical and in Computer Chemistry 65 (2011) 581–593 (Theorem 2.1, p. 582), which states
equality for chemical graphs in which every edge joins vertices with the same pair of degrees,
crediting P. Hansen and D. Vukičević (2007). The source does not prove the case $d > 4$. -/
public theorem zagrebFirstIndex_div_eq_zagrebSecondIndex_div_of_isRegularOfDegree
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (hn : 1 ≤ Fintype.card V) (hm : 1 ≤ G.edgeFinset.card)
    (hreg : G.IsRegularOfDegree d) :
    (G.zagrebFirstIndex : ℝ) / Fintype.card V =
      (G.zagrebSecondIndex : ℝ) / G.edgeFinset.card := by
  have hn0 : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm0 : (G.edgeFinset.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hM1 : (G.zagrebFirstIndex : ℝ) = Fintype.card V * (d : ℝ) ^ 2 := by
    unfold zagrebFirstIndex
    push_cast
    simp_rw [hreg.degree_eq]
    simp
  have hM2 : (G.zagrebSecondIndex : ℝ) = (G.edgeFinset.card : ℝ) * (d : ℝ) ^ 2 := by
    have h2 := two_mul_zagrebSecondIndex_real G
    have hsum :
        (∑ u : V, ∑ v : V, if G.Adj u v then (G.degree u : ℝ) * G.degree v else 0) =
          2 * ((G.edgeFinset.card : ℝ) * (d : ℝ) ^ 2) := by
      have hdeg :
          (∑ u : V, ∑ v : V, if G.Adj u v then (G.degree u : ℝ) * G.degree v else 0) =
            ∑ u : V, ∑ v : V, if G.Adj u v then (1 : ℝ) * (d : ℝ) ^ 2 else 0 := by
        refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
        split_ifs
        · simp only [hreg.degree_eq, one_mul, sq]
        · rfl
      have h1 : (∑ u : V, ∑ v : V, if G.Adj u v then (1 : ℝ) else 0) =
          2 * (G.edgeFinset.card : ℝ) := by
        simp_rw [sum_adj_const_one]
        exact_mod_cast G.sum_degrees_eq_twice_card_edges
      rw [hdeg]
      have hmul :
          (∑ u : V, ∑ v : V, if G.Adj u v then (1 : ℝ) * (d : ℝ) ^ 2 else 0) =
            (∑ u : V, ∑ v : V, if G.Adj u v then (1 : ℝ) else 0) * (d : ℝ) ^ 2 := by
        simp_rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
        split_ifs <;> ring
      rw [hmul, h1]
      ring
    linarith
  rw [hM1, hM2]
  field_simp

/-- **Equality for semiregular bipartite graphs.** Let $G$ be a finite simple graph on
$n = |V| \ge 1$ vertices with $m \ge 1$ edges whose vertices split into a set $A$ of vertices of
degree $a$ and its complement, of vertices of degree $b$, such that every edge joins a vertex of
$A$ to a vertex outside $A$. Then $M_1(G)/n = M_2(G)/m$. The statement has no bound on $a$ or $b$.

Source: B. Liu and Z. You, *A survey on comparing Zagreb indices*, MATCH Communications in
Mathematical and in Computer Chemistry 65 (2011) 581–593 (Theorem 2.1, p. 582), which states
equality for chemical graphs in which every edge joins vertices with the same pair of degrees,
crediting P. Hansen and D. Vukičević (2007). The source does not prove the case of degrees above
$4$. -/
public theorem zagrebFirstIndex_div_eq_zagrebSecondIndex_div_of_semiregular_bipartite
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b : ℕ) (A : Set V) (hn : 1 ≤ Fintype.card V) (hm : 1 ≤ G.edgeFinset.card)
    (hA : ∀ v ∈ A, G.degree v = a) (hB : ∀ v ∉ A, G.degree v = b)
    (hbip : ∀ u v : V, G.Adj u v → (u ∈ A ↔ v ∉ A)) :
    (G.zagrebFirstIndex : ℝ) / Fintype.card V =
      (G.zagrebSecondIndex : ℝ) / G.edgeFinset.card := by
  classical
  have hn0 : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm0 : (G.edgeFinset.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let Afin : Finset V := Finset.univ.filter fun v ↦ v ∈ A
  let Bfin : Finset V := Finset.univ.filter fun v ↦ v ∉ A
  have hnSplit : (Fintype.card V : ℝ) = Afin.card + Bfin.card := by
    have hcard := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
      (p := fun v ↦ v ∈ A)
    rw [Finset.card_univ] at hcard
    exact_mod_cast hcard.symm
  have h1 : (∑ u : V, ∑ v : V, if G.Adj u v then (1 : ℝ) else 0) =
      2 * (G.edgeFinset.card : ℝ) := by
    simp_rw [sum_adj_const_one]
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have hsumA : (Afin.card : ℝ) * a = G.edgeFinset.card := by
    have hL : (∑ u : V, ∑ v : V,
        if G.Adj u v then (if u ∈ A then (1 : ℝ) else 0) else 0) = (Afin.card : ℝ) * a := by
      calc (∑ u : V, ∑ v : V, if G.Adj u v then (if u ∈ A then (1 : ℝ) else 0) else 0)
          = ∑ u : V, if u ∈ A then ∑ v : V, if G.Adj u v then (1 : ℝ) else 0 else 0 := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            by_cases hu : u ∈ A <;> simp [hu]
        _ = ∑ u : V, if u ∈ A then (G.degree u : ℝ) else 0 := by
            simp_rw [sum_adj_const_one]
        _ = ∑ u ∈ Afin, (a : ℝ) := by
            rw [← Finset.sum_filter]
            refine Finset.sum_congr rfl fun u hu ↦ ?_
            rw [hA u (Finset.mem_filter.mp hu).2]
        _ = (Afin.card : ℝ) * a := by simp
    have hcomm : (∑ u : V, ∑ v : V,
        if G.Adj u v then (if v ∈ A then (1 : ℝ) else 0) else 0) =
        ∑ u : V, ∑ v : V, if G.Adj u v then (if u ∈ A then (1 : ℝ) else 0) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
      simp only [G.adj_comm]
    have hsum2 : (∑ u : V, ∑ v : V,
        if G.Adj u v then
          (if u ∈ A then (1 : ℝ) else 0) + (if v ∈ A then (1 : ℝ) else 0)
        else 0) =
        ∑ u : V, ∑ v : V, if G.Adj u v then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases huv : G.Adj u v
      · have hiff := hbip u v huv
        by_cases hu : u ∈ A
        · simp [huv, hu, hiff.mp hu]
        · have hv : v ∈ A := by tauto
          simp [huv, hu, hv]
      · simp [huv]
    have hadd : (∑ u : V, ∑ v : V,
        if G.Adj u v then
          (if u ∈ A then (1 : ℝ) else 0) + (if v ∈ A then (1 : ℝ) else 0)
        else 0) =
        (∑ u : V, ∑ v : V, if G.Adj u v then (if u ∈ A then (1 : ℝ) else 0) else 0) +
          ∑ u : V, ∑ v : V, if G.Adj u v then (if v ∈ A then (1 : ℝ) else 0) else 0 := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      split_ifs <;> ring
    linarith
  have hsumB : (Bfin.card : ℝ) * b = G.edgeFinset.card := by
    have hdegAll : (∑ u : V, (G.degree u : ℝ)) =
        (Afin.card : ℝ) * a + (Bfin.card : ℝ) * b := by
      calc (∑ u : V, (G.degree u : ℝ))
          = (∑ u ∈ Afin, (G.degree u : ℝ)) + (∑ u ∈ Bfin, (G.degree u : ℝ)) := by
            exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun u ↦ u ∈ A)
              (fun u ↦ (G.degree u : ℝ))).symm
        _ = (∑ u ∈ Afin, (a : ℝ)) + (∑ u ∈ Bfin, (b : ℝ)) := by
            congr 1
            · exact Finset.sum_congr rfl fun u hu ↦ by rw [hA u (Finset.mem_filter.mp hu).2]
            · exact Finset.sum_congr rfl fun u hu ↦ by rw [hB u (Finset.mem_filter.mp hu).2]
        _ = (Afin.card : ℝ) * a + (Bfin.card : ℝ) * b := by simp
    have htwice : (∑ u : V, (G.degree u : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
      exact_mod_cast G.sum_degrees_eq_twice_card_edges
    linarith
  have hM1 : (G.zagrebFirstIndex : ℝ) = (Fintype.card V : ℝ) * ((a : ℝ) * b) := by
    calc (G.zagrebFirstIndex : ℝ)
        = ∑ u : V, (G.degree u : ℝ) ^ 2 := by unfold zagrebFirstIndex; push_cast; rfl
      _ = (∑ u ∈ Afin, (G.degree u : ℝ) ^ 2) + (∑ u ∈ Bfin, (G.degree u : ℝ) ^ 2) := by
          exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun u ↦ u ∈ A)
            (fun u ↦ (G.degree u : ℝ) ^ 2)).symm
      _ = (∑ _u ∈ Afin, (a : ℝ) ^ 2) + (∑ _u ∈ Bfin, (b : ℝ) ^ 2) := by
          congr 1
          · exact Finset.sum_congr rfl fun u hu ↦ by rw [hA u (Finset.mem_filter.mp hu).2]
          · exact Finset.sum_congr rfl fun u hu ↦ by rw [hB u (Finset.mem_filter.mp hu).2]
      _ = ((Afin.card : ℝ) * a) * a + ((Bfin.card : ℝ) * b) * b := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          ring
      _ = (G.edgeFinset.card : ℝ) * a + (G.edgeFinset.card : ℝ) * b := by rw [hsumA, hsumB]
      _ = (Bfin.card : ℝ) * b * a + (Afin.card : ℝ) * a * b := by rw [hsumA, hsumB]
      _ = (Fintype.card V : ℝ) * ((a : ℝ) * b) := by rw [hnSplit]; ring
  have hM2 : (G.zagrebSecondIndex : ℝ) = (G.edgeFinset.card : ℝ) * ((a : ℝ) * b) := by
    have h2 := two_mul_zagrebSecondIndex_real G
    have hsum :
        (∑ u : V, ∑ v : V, if G.Adj u v then (G.degree u : ℝ) * G.degree v else 0) =
          2 * ((G.edgeFinset.card : ℝ) * ((a : ℝ) * b)) := by
      have hdeg :
          (∑ u : V, ∑ v : V, if G.Adj u v then (G.degree u : ℝ) * G.degree v else 0) =
            ∑ u : V, ∑ v : V, if G.Adj u v then (1 : ℝ) * ((a : ℝ) * b) else 0 := by
        refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
        split_ifs with huv
        · have hiff := hbip u v huv
          by_cases hu : u ∈ A
          · rw [hA u hu, hB v (hiff.mp hu), one_mul]
          · have hv : v ∈ A := by tauto
            rw [hB u hu, hA v hv, one_mul, mul_comm]
        · rfl
      have hmul :
          (∑ u : V, ∑ v : V, if G.Adj u v then (1 : ℝ) * ((a : ℝ) * b) else 0) =
            (∑ u : V, ∑ v : V, if G.Adj u v then (1 : ℝ) else 0) * ((a : ℝ) * b) := by
        simp_rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
        split_ifs <;> ring
      rw [hdeg, hmul, h1]
      ring
    linarith
  rw [hM1, hM2]
  field_simp

/-- **The inequality is not valid for all graphs.** For the disjoint union $K_{1,5} \cup K_3$
on `Fin 9`, with $m = 8$ edges and $M_1 = 42$, $M_2 = 37$, one has

$$\frac{M_2}{m} = \frac{37}{8} < \frac{14}{3} = \frac{M_1}{n}.$$

The theorem exports $M_1 = 42$, $M_2 = 37$, $m = 8$, the existential witness
$\exists v : \mathrm{Fin}\,9,\, 4 < \deg(v)$ (proved via the calculation $\deg(0) = 5$), and
$M_2/m < M_1/9$.

Source: S. Stevanović, *On a relation between the Zagreb indices*, Croatica Chemica Acta 84(1)
(2011) 17–19, https://doi.org/10.5562/cca1579 (p. 18), which attributes $K_{1,5} \cup K_3$ as
the smallest counterexample to P. Hansen and D. Vukičević (minimality is not proved here);
B. Liu and Z. You, *A survey on comparing Zagreb indices*, MATCH Communications in Mathematical
and in Computer Chemistry 65 (2011) 581–593 (p. 583). -/
public theorem zagrebSecondIndex_div_lt_zagrebFirstIndex_div_starK15UnionTriangleGraph :
    starK15UnionTriangleGraph.zagrebFirstIndex = 42 ∧
      starK15UnionTriangleGraph.zagrebSecondIndex = 37 ∧
      starK15UnionTriangleGraph.edgeFinset.card = 8 ∧
      (∃ v : Fin 9, 4 < starK15UnionTriangleGraph.degree v) ∧
      (starK15UnionTriangleGraph.zagrebSecondIndex : ℝ) /
          starK15UnionTriangleGraph.edgeFinset.card <
        (starK15UnionTriangleGraph.zagrebFirstIndex : ℝ) / 9 := by
  have hM1 : starK15UnionTriangleGraph.zagrebFirstIndex = 42 := by decide +kernel
  have hM2 : starK15UnionTriangleGraph.zagrebSecondIndex = 37 := by
    rw [zagrebSecondIndex_eq_sum_lt]
    decide +kernel
  have hm : starK15UnionTriangleGraph.edgeFinset.card = 8 := by decide +kernel
  have hdeg : 4 < starK15UnionTriangleGraph.degree 0 := by decide
  refine ⟨hM1, hM2, hm, ⟨0, hdeg⟩, ?_⟩
  rw [hM1, hM2, hm]
  norm_num

end SimpleGraph

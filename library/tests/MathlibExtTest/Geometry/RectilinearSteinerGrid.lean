/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
public import MathlibExt.Geometry.RectilinearSteinerGrid

/-! Small configurations for grid membership and rectilinear tree costs. -/

namespace RectilinearSteiner.Test

open Finset SimpleGraph

private abbrev Point := Fin 2 → ℝ
private def a : Point := ![0, 0]
private def b : Point := ![2, 0]
private def c : Point := ![1, 1]
private def mid : Point := ![1, 0]
private noncomputable def terminals : Finset Point := {a, b, c}

-- The median uses the first coordinate of c and the second coordinate of a.
private theorem median_candidate : {mid} ∈ candidates terminals := by
  classical
  apply mem_powerset.mpr
  apply singleton_subset_iff.mpr
  refine mem_sdiff.mpr ⟨mem_hananGrid.mpr ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ⟨c, by simp [terminals], rfl⟩
    · exact ⟨a, by simp [terminals], rfl⟩
  · simp [terminals, mid, a, b, c, funext_iff, Fin.forall_fin_two]

-- An axis hyperplane alone does not suffice: 1/2 is not a terminal ordinate.
example : (![1, 1 / 2] : Point) ∉ hananGrid terminals := by
  intro h
  obtain ⟨p, hp, he⟩ := mem_hananGrid.mp h 1
  simp only [terminals, mem_insert, mem_singleton] at hp
  rcases hp with rfl | rfl | rfl <;> norm_num [a, b, c] at he

-- Repetitions do not enlarge the discrete search space.
example : candidates ([a, b, a, c].toFinset) = candidates terminals := by
  classical
  congr 1
  ext p
  simp [terminals, or_left_comm]

private theorem card_terminals : terminals.card = 3 := by
  classical
  norm_num [terminals, a, b, c, funext_iff, Fin.forall_fin_two]

private theorem terminal_pair_cost {x y : terminals} (hxy : x ≠ y) :
    rectilinearWeight terminals s(x, y) = 2 := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨y, hy⟩ := y
  simp only [terminals, mem_insert, mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first | exact (hxy rfl).elim | norm_num [rectilinearWeight_mk, Fin.sum_univ_two, a, b, c]

-- Every terminal-only tree has exactly two edges, each of rectilinear length two.
private theorem terminal_triangle_mst : mstLength terminals (by simp [terminals]) = 4 := by
  classical
  obtain ⟨G, hG, hcost⟩ := mem_spanningCosts.mp
    (min'_mem _ (spanningCosts_nonempty (show terminals.Nonempty by simp [terminals])))
  change (spanningCosts terminals).min' _ = 4
  rw [← hcost, hG.edgeWeightSum_of_eq_const _ 2 (fun e he => ?_), Fintype.card_coe, card_terminals]
  · norm_num
  · induction e using Sym2.inductionOn with
    | _ x y => exact terminal_pair_cost (he : G.Adj x y).ne

private noncomputable def augmented : Finset Point := terminals ∪ {mid}
private noncomputable def center : augmented := ⟨mid, by simp [augmented]⟩

private theorem star_unit_edge (e : Sym2 augmented)
    (he : e ∈ (starGraph center).edgeSet) : rectilinearWeight augmented e = 1 := by
  induction e using Sym2.inductionOn with
  | _ x y =>
    have spoke (v : augmented) (hv : v ≠ center) :
        rectilinearWeight augmented s(v, center) = 1 := by
      have hnot : v.val ≠ mid := fun h => hv (Subtype.ext h)
      have h := v.property
      simp only [augmented, terminals, mem_union, mem_insert, mem_singleton] at h
      rw [rectilinearWeight_mk]
      rcases h with (ha | hb | hc) | hm
      · norm_num [ha, center, mid, a, Fin.sum_univ_two]
      · norm_num [hb, center, mid, b, Fin.sum_univ_two]
      · norm_num [hc, center, mid, c, Fin.sum_univ_two]
      · exact (hnot hm).elim
    rcases starGraph_adj.mp (he : (starGraph center).Adj x y) with ⟨hne, rfl | rfl⟩
    · rw [Sym2.eq_swap]
      exact spoke y hne.symm
    · exact spoke x hne

private theorem median_star_cost :
    (starGraph center).edgeWeightSum (rectilinearWeight augmented) = 3 := by
  classical
  have hm := (mem_sdiff.mp (mem_powerset.mp median_candidate (mem_singleton_self mid))).2
  have hc : augmented.card = 4 := by simp [augmented, union_singleton, hm, card_terminals]
  rw [(isTree_starGraph center).edgeWeightSum_of_eq_const _ 1 star_unit_edge, Fintype.card_coe, hc]
  norm_num

-- A concrete tree makes the exhaustive search strictly better than the terminal-only MST.
private theorem median_improves : exhaustiveLength terminals (by simp [terminals]) <
    mstLength terminals (by simp [terminals]) := by
  have h := exhaustiveLength_le (by simp [terminals]) median_candidate
  have hc : (3 : ℝ) ∈ spanningCosts augmented :=
    mem_spanningCosts.mpr ⟨_, isTree_starGraph center, median_star_cost⟩
  rw [terminal_triangle_mst]
  exact (h.trans (min'_le _ _ hc)).trans_lt (by norm_num)

-- The Hanan grid of one point contains no optional Steiner point, even in dimension zero.
example {d : ℕ} (p : Fin d → ℝ) : candidates {p} = {∅} := by
  classical
  have hg : hananGrid {p} = {p} := by
    ext q
    simp only [mem_hananGrid, mem_singleton, exists_eq_left]
    exact ⟨fun h => (funext h).symm, fun h i => congrFun h.symm i⟩
  simp [candidates, hg]

-- A degree-two terminal is allowed: the star centered at a terminal contributes its actual cost.
example : ∃ r : terminals, (starGraph r).degree r = 2 ∧
    (starGraph r).edgeWeightSum (rectilinearWeight terminals) ∈ spanningCosts terminals := by
  let r : terminals := ⟨a, by simp [terminals]⟩
  exact ⟨r, by rw [degree_starGraph_center, Fintype.card_coe, card_terminals],
    mem_spanningCosts.mpr ⟨_, isTree_starGraph r, rfl⟩⟩

-- Three independent axis choices need not come from one terminal or from integral data.
example : (![-1, 2, 1 / 2] : Fin 3 → ℝ) ∈
    hananGrid {(![-1, 0, 0] : Fin 3 → ℝ), ![0, 2, 0], ![0, 0, 1 / 2]} := by
  apply mem_hananGrid.mpr
  intro i
  fin_cases i
  · exact ⟨![-1, 0, 0], by simp, rfl⟩
  · exact ⟨![0, 2, 0], by simp, rfl⟩
  · exact ⟨![0, 0, 1 / 2], by simp, rfl⟩

private theorem example_grid_card : (hananGrid terminals).card = 6 := by
  classical
  rw [hananGrid, Fintype.card_piFinset, Fin.prod_univ_two]
  norm_num [terminals, a, b, c]

private theorem example_optional_card : (hananGrid terminals \ terminals).card = 3 := by
  rw [card_sdiff_of_subset (subset_hananGrid _), example_grid_card, card_terminals]

-- The eight subsets give 3 + 3*6 + 3*10 + 15 pairs, not eight copies of the largest graph.
private theorem example_pair_count : ∑ T ∈ candidates terminals, (terminals ∪ T).card.choose 2 =
    66 := by
  rw [sum_choose_card_union_candidates, example_optional_card, card_terminals]
  decide

example : ∑ T ∈ candidates terminals, (terminals ∪ T).card.choose 2 ≤ 120 := by
  have hsize (T : Finset Point) (hT : T ∈ candidates terminals) : (terminals ∪ T).card ≤ 6 := by
    rw [← example_grid_card]
    exact card_le_card (union_subset (subset_hananGrid _) ((mem_powerset.mp hT).trans sdiff_subset))
  have h := sum_choose_card_union_le (S := terminals) (Subset.rfl) 6 hsize
  rw [example_optional_card] at h
  exact h

-- Each pair has two coordinates. This counts pair-coordinate entries, not time.
example : (∑ T ∈ candidates terminals, (terminals ∪ T).card.choose 2) * Fintype.card (Fin 2) =
    132 := by rw [example_pair_count]; decide

-- In one dimension the unrestricted competitors can spend one unit even though the terminal
-- set and its entire grid consist only of zero. No tree on that grid can have cost one.
public theorem off_grid_competitor :
    1 ∈ steinerCosts ({0} : Finset (Fin 1 → ℝ)) ∧
      ¬ ∃ V : Finset (Fin 1 → ℝ), {0} ⊆ V ∧ V ⊆ hananGrid {0} ∧ 1 ∈ spanningCosts V := by
  classical
  let Z : Finset (Fin 1 → ℝ) := {0}
  let V : Finset (Fin 1 → ℝ) := {0, 1}
  have h01 : (0 : Fin 1 → ℝ) ≠ 1 := fun h => zero_ne_one (congrFun h 0)
  have hv : V.card = 2 := by simp [V, h01]
  let r : V := ⟨0, by simp [V]⟩
  constructor
  · refine ⟨V, by simp [V], mem_spanningCosts.mpr ⟨_, isTree_starGraph r, ?_⟩⟩
    rw [(isTree_starGraph r).edgeWeightSum_of_eq_const _ 1 (fun e he => ?_), Fintype.card_coe, hv]
    · norm_num
    · induction e using Sym2.inductionOn with
      | _ x y =>
        have hn : x.val ≠ y.val := fun h =>
          (SimpleGraph.Adj.ne (G := starGraph r) (a := x) (b := y) he) (Subtype.ext h)
        have hx : x.val = 0 ∨ x.val = 1 := by simpa only [V, mem_insert, mem_singleton] using x.prop
        have hy : y.val = 0 ∨ y.val = 1 := by simpa only [V, mem_insert, mem_singleton] using y.prop
        rcases hx with hx | hx <;> rcases hy with hy | hy <;>
          simp [rectilinearWeight_mk, hx, hy] at hn ⊢
  · rintro ⟨U, hZU, hUg, hc⟩
    have hg : hananGrid Z = Z := by
      ext q
      simp only [Z, mem_hananGrid, mem_singleton, exists_eq_left]
      exact ⟨fun h => (funext h).symm, fun h i => congrFun h.symm i⟩
    have hU : U = Z := Subset.antisymm (hUg.trans hg.subset) hZU
    subst U
    obtain ⟨G, hG, hcost⟩ := mem_spanningCosts.mp hc
    have hs : Z.card = 1 := by simp [Z]
    have hz := hG.edgeWeightSum_of_eq_const (rectilinearWeight Z) 0 (fun e he => by
      induction e using Sym2.inductionOn with
      | _ x y => exact ((he : G.Adj x y).ne (Subsingleton.elim _ _)).elim)
    rw [Fintype.card_coe, hs] at hz
    norm_num [hcost] at hz

-- Without the subset hypothesis the uniform bound can fail: {0} is not optional here.
-- Counting both ∅ and {0} duplicates the sole pair, despite every augmented set having size 2.
private theorem noncandidate_family_exceeds_bound :
    let S : Finset (Fin 1 → ℝ) := {0, 1}
    let F : Finset (Finset (Fin 1 → ℝ)) := {∅, {0}}
    ¬ F ⊆ candidates S ∧ (∀ T ∈ F, (S ∪ T).card ≤ 2) ∧
      2 ^ (hananGrid S \ S).card * Nat.choose 2 2 < ∑ T ∈ F, (S ∪ T).card.choose 2 := by
  classical
  intro S F
  have h01 : (0 : Fin 1 → ℝ) ≠ 1 := fun h => zero_ne_one (congrFun h 0)
  have h0 : (0 : Fin 1 → ℝ) ∈ S := by simp [S]
  have hsz : S.card = 2 := by simp [S, h01]
  have hun : S ∪ {0} = S := union_eq_left.mpr (singleton_subset_iff.mpr h0)
  have hg : hananGrid S = S := by
    apply Subset.antisymm _ (subset_hananGrid _)
    intro q hq
    obtain ⟨p, hp, he⟩ := mem_hananGrid.mp hq 0
    have heq : p = q := funext fun i => Subsingleton.elim i 0 ▸ he
    exact heq ▸ hp
  refine ⟨fun h => ?_, ?_, ?_⟩
  · have hbad := mem_powerset.mp (h (show {0} ∈ F by simp [F])) (mem_singleton_self _)
    exact (mem_sdiff.mp hbad).2 h0
  · intro T hT
    rcases (show T = ∅ ∨ T = {0} by simpa [F] using hT) with rfl | rfl <;> simp [hsz, hun]
  · simp [hg, F, hun, hsz]

end RectilinearSteiner.Test

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Approximation.HypergraphThresholdVertexCover
public import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.NormNum

/-!
# Rounding alignment conflicts on an optical map

An alignment is indexed by an optical molecule and a contig. The two input families record
orientation disagreements and significant distance discrepancies, respectively; deciding which
measurements are significant is outside the model. The four alignments implicated by a report
form a rectangle. We use the vertex cover, LP relaxation, inclusive threshold and forward scan
of `Cslib.Algorithms.Lean.Approximation.HypergraphThresholdVertexCover`. For any finite edge
family on vertices with decidable equality, `greedyPrune_changes_iff` says that a scan prefix
changes on appending a vertex exactly when that vertex hits an edge disjoint from the kept set.
This is a condition at the time of the choice, not inclusion-minimality of the final cover.

Source: W. Pan, S. I. Wanamaker, A. M. V. Ah-Fong, H. S. Judelson and S. Lonardi,
“Novo&Stitch: accurate reconciliation of genome assemblies via optical maps”, *Bioinformatics*
34 (2018), §3.1.1, Algorithm 1 and Theorem 1. The sharp example below concerns the scan with
nonnegative confidence weights, not an assertion about measured alignments.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Domains.Biology.ComputationalBiology.ConflictHypergraphRounding

open Cslib.Algorithms.Lean.Approximation.HypergraphThresholdVertexCover
open scoped BigOperators

/-- For molecule and contig types with decidable equality, take the union of the orientation and
 distance conflict reports. A reported pair of finite index sets contributes its Cartesian product
 exactly when it contains two distinct molecules and two distinct contigs. -/
def conflictEdges {M P : Type*} [DecidableEq M] [DecidableEq P]
    (orientation distance : Finset (Finset M × Finset P)) : Finset (Finset (M × P)) :=
  ((orientation ∪ distance).filter fun q => q.1.card = 2 ∧ q.2.card = 2).image
    fun q => q.1 ×ˢ q.2

/-- For any two finite report families on molecules and contigs with decidable equality,
 every member of their conflict edge family consists of exactly four alignments. -/
theorem card_conflictEdge {M P : Type*} [DecidableEq M] [DecidableEq P]
    {orientation distance : Finset (Finset M × Finset P)} {e : Finset (M × P)}
    (he : e ∈ conflictEdges orientation distance) : e.card = 4 := by
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp he
  obtain ⟨hm, hp⟩ := (Finset.mem_filter.mp hq).2
  rw [Finset.card_product, hm, hp]

/-- On a finite vertex type with decidable equality, suppose `0 < k`, every edge of `E` has
 at most `k` vertices, all weights `w` are nonnegative, `x` is LP-optimal, `L` lists exactly
 the vertices with `1 / k ≤ x v`, and `D` is any integral cover. Both the threshold and the
 pruned set cover `E`; the pruned set is contained in the threshold set, and their weights,
 `k` times the LP objective, and `k` times the weight of `D` form a nondecreasing chain. -/
theorem roundingChain {V : Type*} [Fintype V] [DecidableEq V] {E : Finset (Finset V)}
    {k : ℕ} (hk : 0 < k) (hrank : ∀ e ∈ E, e.card ≤ k) {w x : V → ℝ} (hw : ∀ v, 0 ≤ w v)
    (hx : IsOptimalFractionalCover E w x) {L : List V} (hL : L.toFinset = thresholdSet x k)
    {D : Finset V} (hD : IsVertexCover E D) :
    let S := thresholdSet x k
    let C := greedyPrune E L
    IsVertexCover E S ∧ C ⊆ S ∧ IsVertexCover E C ∧ coverWeight w C ≤ coverWeight w S ∧
      coverWeight w S ≤ k * dotProduct w x ∧ k * dotProduct w x ≤ k * coverWeight w D := by
  dsimp only
  have hS := thresholdSet_isVertexCover hk hrank hx.1
  obtain ⟨hy, hcost⟩ := integral_relaxation hD w
  refine ⟨hS, hL ▸ greedyPrune_subset E L, greedyPrune_isVertexCover (hL ▸ hS),
    hL ▸ Finset.sum_le_sum_of_subset_of_nonneg (greedyPrune_subset E L) fun v _ _ => hw v,
    thresholdSet_weight_le hk hw (fun v => (hx.1.1 v).1), ?_⟩
  exact mul_le_mul_of_nonneg_left ((hx.2 _ hy).trans_eq hcost) (Nat.cast_nonneg k)

/-- For finite molecule and contig types with decidable equality, let `E` be the conflicts from
 the two report families and let all confidence weights be nonnegative. If `x` is LP-optimal
 for `E`, `L` lists exactly the alignments at or above `1/4` in any order (including decreasing
 LP value), and `D` covers `E`, the pruned set covers `E` and weighs at most four times `D`. -/
theorem alignmentConflictRounding {M P : Type*} [Fintype M] [Fintype P]
    [DecidableEq M] [DecidableEq P] (orientation distance : Finset (Finset M × Finset P))
    {w x : M × P → ℝ} (hw : ∀ v, 0 ≤ w v)
    (hx : IsOptimalFractionalCover (conflictEdges orientation distance) w x)
    {L : List (M × P)} (hL : L.toFinset = thresholdSet x 4) {D : Finset (M × P)}
    (hD : IsVertexCover (conflictEdges orientation distance) D) :
    IsVertexCover (conflictEdges orientation distance)
        (greedyPrune (conflictEdges orientation distance) L) ∧
      coverWeight w (greedyPrune (conflictEdges orientation distance) L) ≤ 4 * coverWeight w D := by
  obtain ⟨hc, hbound⟩ := greedyPrune_four_approx (fun _ he => (card_conflictEdge he).le) hw hx hL
  exact ⟨hc, hbound D hD⟩

section Sharpness

-- Only the four corners of the upper-left rectangle have positive weight. Each has its own
-- satellite rectangle through (2, 2), disjoint from the other three positive-weight corners.
-- Thus all four can make genuine new hits even though a later zero-weight site covers all
-- satellites. The upper-left rectangle alone supplies the matching LP lower bound.
private abbrev Site := Fin 3 × Fin 3

private def coreIndices : Finset (Fin 3) := {0, 1}

private def core : Finset Site := coreIndices.product coreIndices

private def satellites : Finset (Finset (Fin 3) × Finset (Fin 3)) :=
  core.image fun p => ({p.1, 2}, {p.2, 2})

private def edges : Finset (Finset Site) := conflictEdges {(coreIndices, coreIndices)} satellites

private noncomputable def confidence : Site → ℝ := core.piecewise 1 0

private noncomputable def quarter (_ : Site) : ℝ := 1 / 4

private def scan : List Site :=
  [(0, 0), (0, 1), (1, 0), (1, 1), (0, 2), (1, 2), (2, 0), (2, 1), (2, 2)]

private def cheapCover : Finset Site := {(0, 0), (2, 2)}

private theorem core_objective (y : Site → ℝ) :
    dotProduct confidence y = ∑ v ∈ core, y v := by
  simp [dotProduct, confidence, Finset.piecewise, ite_mul]

private theorem quarter_optimal : IsOptimalFractionalCover edges confidence quarter := by
  have hc : core.card = 4 := by decide
  refine ⟨⟨fun _ => by norm_num [quarter], fun e he => ?_⟩, fun y hy => ?_⟩
  · norm_num [quarter, Finset.sum_const, card_conflictEdge he]
  · rw [core_objective, core_objective]
    have h := hy.2 core (by decide)
    norm_num [quarter, Finset.sum_const, hc] at ⊢
    exact h

private theorem quarter_value : dotProduct confidence quarter = 1 := by
  rw [core_objective]
  norm_num [quarter, Finset.sum_const, show core.card = 4 by decide]

private theorem weight_core : coverWeight confidence core = 4 := by
  calc
    coverWeight confidence core = ∑ _v ∈ core, (1 : ℝ) := by
      apply Finset.sum_congr rfl
      intro v hv
      simp [confidence, Finset.piecewise, hv]
    _ = 4 := by simp [show core.card = 4 by decide]

set_option maxRecDepth 8192 in
/-- On three molecules and three contigs there exist two finite report families yielding five
rectangles, nonnegative weights, a constant-quarter optimal LP solution of value one, a
repetition-free decreasing (ties allowed) scan of exactly the quarter-threshold set, and a
minimum-weight integral cover of weight one. The pruned set is a cover of weight four times
this positive LP optimum. -/
theorem four_tight_after_pruning :
    ∃ (orientation distance : Finset (Finset (Fin 3) × Finset (Fin 3)))
      (w x : Fin 3 × Fin 3 → ℝ) (L : List (Fin 3 × Fin 3)) (D : Finset (Fin 3 × Fin 3)),
      let E := conflictEdges orientation distance
      E.card = 5 ∧ (∀ v, 0 ≤ w v) ∧ (∀ v, x v = 1 / 4) ∧ IsOptimalFractionalCover E w x ∧
        dotProduct w x = 1 ∧ L.Nodup ∧ L.Pairwise (fun a b => x b ≤ x a) ∧
        L.toFinset = thresholdSet x 4 ∧ IsVertexCover E (greedyPrune E L) ∧
        coverWeight w (greedyPrune E L) = 4 * dotProduct w x ∧ IsVertexCover E D ∧
        coverWeight w D = 1 ∧ ∀ B, IsVertexCover E B → coverWeight w D ≤ coverWeight w B := by
  refine ⟨{(coreIndices, coreIndices)}, satellites, confidence, quarter, scan, cheapCover, ?_⟩
  have hD : IsVertexCover edges cheapCover := by
    unfold IsVertexCover
    decide
  have hcheap : coverWeight confidence cheapCover = 1 := by
    norm_num [coverWeight, confidence, cheapCover, core, coreIndices, Finset.piecewise]
    decide
  have hscan : scan.toFinset = thresholdSet quarter 4 := by
    rw [show thresholdSet quarter 4 = Finset.univ by simp [thresholdSet, quarter]]
    decide
  have hkept : greedyPrune edges scan = core := by decide
  refine ⟨by decide, fun v => ?_, fun _ => rfl, quarter_optimal, quarter_value, by decide, ?_,
    hscan, greedyPrune_isVertexCover (hscan ▸ thresholdSet_isVertexCover (by decide : 0 < 4)
      (fun _ he => (card_conflictEdge he).le) quarter_optimal.1), ?_, hD, hcheap, ?_⟩
  · by_cases hv : v ∈ core <;> simp [confidence, Finset.piecewise, hv]
  · simp [scan, quarter]
  · change coverWeight confidence (greedyPrune edges scan) = 4 * dotProduct confidence quarter
    rw [hkept, weight_core, quarter_value, mul_one]
  · intro B hB
    obtain ⟨hy, hcost⟩ := integral_relaxation hB confidence
    rw [hcheap, ← quarter_value]
    exact (quarter_optimal.2 _ hy).trans_eq hcost

end Sharpness

end Domains.Biology.ComputationalBiology.ConflictHypergraphRounding

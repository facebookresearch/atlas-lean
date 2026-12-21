/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ThreeColorabilityC4C5Free

/-!
# 3-COLORABILITY OF (C4,C5)-FREE GRAPHS NP membership tests

The tests exercise `threeColorabilityC4C5FreeDec` and `threeColorabilityC4C5Free_mem_NP` on empty
and sparse graphs, a triangle, a chorded 4-cycle (diamond), `K_4`, induced `C_4` and `C_5`
instances, wrong color bounds, malformed edge lists, undecodable bitstrings, and a non-canonical
binary encoding, and extract the verifier provided by `threeColorabilityC4C5Free_mem_NP`.
-/

namespace CSLibExtTest.Complexity.NPComplete.ThreeColorabilityC4C5Free

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete
open MetaMathlibExt.Complexity.NPComplete.GraphColoring (GraphColoringInstance)
open MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityC4C5Free

private theorem no_ind_cycle_of_card_lt {n k : ℕ} {G : SimpleGraph (Fin n)} (h : n < k) :
    ¬ (SimpleGraph.cycleGraph k).IsIndContained G := by
  rintro ⟨f⟩
  have hle : Fintype.card (Fin k) ≤ Fintype.card (Fin n) :=
    Fintype.card_le_of_injective f f.injective
  simp only [Fintype.card_fin] at hle
  omega

-- Empty graph `(0, [], 3)` is accepted.
example : threeColorabilityC4C5FreeDec
    (bitEncode ((0, [], 3) : GraphColoringInstance)) = true := by
  classical
  simp only [threeColorabilityC4C5FreeDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨⟨⟨by simp, by simp⟩, by decide, no_ind_cycle_of_card_lt (by decide)⟩,
    no_ind_cycle_of_card_lt (by decide), rfl⟩, ?_⟩
  exact ⟨SimpleGraph.Coloring.mk (fun v => v.elim0) (fun {v} => v.elim0)⟩

-- Sparse graph with isolated vertices `(100, [(0, 1)], 3)` is accepted.
example : threeColorabilityC4C5FreeDec
    (bitEncode ((100, [(0, 1)], 3) : GraphColoringInstance)) = true := by
  classical
  simp only [threeColorabilityC4C5FreeDec, bitDecode_bitEncode, decide_eq_true_eq]
  have hno4 : ¬ (SimpleGraph.cycleGraph 4).IsIndContained
      (GraphColoring.Graph (100, [(0, 1)], 3)) := by
    rintro ⟨f⟩
    have h01 : (GraphColoring.Graph (100, [(0, 1)], 3)).Adj (f 0) (f 1) :=
      f.map_rel_iff.mpr (by decide)
    have h12 : (GraphColoring.Graph (100, [(0, 1)], 3)).Adj (f 1) (f 2) :=
      f.map_rel_iff.mpr (by decide)
    change (f 0) ≠ (f 1) ∧ (((f 0).val, (f 1).val) ∈ [(0, 1)] ∨
      ((f 1).val, (f 0).val) ∈ [(0, 1)]) at h01
    change (f 1) ≠ (f 2) ∧ (((f 1).val, (f 2).val) ∈ [(0, 1)] ∨
      ((f 2).val, (f 1).val) ∈ [(0, 1)]) at h12
    have h02 : f 0 ≠ f 2 := fun h => by exact absurd (f.injective h) (by decide)
    simp only [List.mem_singleton, Prod.mk.injEq] at h01 h12
    rcases h01.2 with ⟨h0, h1⟩ | ⟨h1, h0⟩ <;> rcases h12.2 with ⟨h1', h2⟩ | ⟨h2, h1'⟩
    · omega
    · exact h02 (Fin.ext (by omega))
    · exact h02 (Fin.ext (by omega))
    · omega
  have hno5 : ¬ (SimpleGraph.cycleGraph 5).IsIndContained
      (GraphColoring.Graph (100, [(0, 1)], 3)) := by
    rintro ⟨f⟩
    have h01 : (GraphColoring.Graph (100, [(0, 1)], 3)).Adj (f 0) (f 1) :=
      f.map_rel_iff.mpr (by decide)
    have h12 : (GraphColoring.Graph (100, [(0, 1)], 3)).Adj (f 1) (f 2) :=
      f.map_rel_iff.mpr (by decide)
    change (f 0) ≠ (f 1) ∧ (((f 0).val, (f 1).val) ∈ [(0, 1)] ∨
      ((f 1).val, (f 0).val) ∈ [(0, 1)]) at h01
    change (f 1) ≠ (f 2) ∧ (((f 1).val, (f 2).val) ∈ [(0, 1)] ∨
      ((f 2).val, (f 1).val) ∈ [(0, 1)]) at h12
    have h02 : f 0 ≠ f 2 := fun h => by exact absurd (f.injective h) (by decide)
    simp only [List.mem_singleton, Prod.mk.injEq] at h01 h12
    rcases h01.2 with ⟨h0, h1⟩ | ⟨h1, h0⟩ <;> rcases h12.2 with ⟨h1', h2⟩ | ⟨h2, h1'⟩
    · omega
    · exact h02 (Fin.ext (by omega))
    · exact h02 (Fin.ext (by omega))
    · omega
  refine ⟨⟨⟨⟨by simp, by simp⟩, by decide, hno4⟩, hno5, rfl⟩, ?_⟩
  refine ⟨SimpleGraph.Coloring.mk (fun v => if v.val = 0 then 0 else 1) ?_⟩
  intro u v huv
  change u ≠ v ∧ ((u.val, v.val) ∈ [(0, 1)] ∨ (v.val, u.val) ∈ [(0, 1)]) at huv
  simp only [List.mem_singleton, Prod.mk.injEq] at huv
  rcases huv.2 with ⟨hu, hv⟩ | ⟨hv, hu⟩ <;> simp [hu, hv]

-- Triangle `K_3` is accepted.
example : threeColorabilityC4C5FreeDec
    (bitEncode ((3, [(0, 1), (1, 2), (0, 2)], 3) : GraphColoringInstance)) = true := by
  classical
  simp only [threeColorabilityC4C5FreeDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨⟨⟨by decide, by decide⟩, by decide, no_ind_cycle_of_card_lt (by decide)⟩,
    no_ind_cycle_of_card_lt (by decide), rfl⟩, ?_⟩
  exact ⟨SimpleGraph.Coloring.mk (fun v => v) (fun {_ _} huv => huv.1)⟩

-- Diamond `K_4 - e`: contains a non-induced 4-cycle (with chord `(0, 2)`), has no induced `C_4`
-- or `C_5`, and is 3-colorable, so it is accepted.
private def diamond : GraphColoringInstance :=
  (4, [(0, 1), (1, 2), (2, 3), (0, 3), (0, 2)], 3)

private theorem diamond_nonadj (u v : Fin 4) (hne : u ≠ v)
    (hn : ¬ (GraphColoring.Graph diamond).Adj u v) :
    (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) := by
  fin_cases u <;> fin_cases v <;>
    simp_all [diamond, GraphColoring.Graph, Cslib.Complexity.Karp.edgeGraph]

private theorem diamond_accepted : threeColorabilityC4C5FreeDec (bitEncode diamond) = true := by
  have hwf : GraphColoring.WellFormed diamond := by
    refine ⟨by decide, by decide⟩
  classical
  simp only [threeColorabilityC4C5FreeDec, bitDecode_bitEncode, decide_eq_true_eq]
  have hno4 : ¬ (SimpleGraph.cycleGraph 4).IsIndContained (GraphColoring.Graph diamond) := by
    rintro ⟨f⟩
    -- Every pair of vertices in `diamond` is adjacent except `{1, 3}`, whereas `C_4` has two
    -- non-adjacent pairs `{0, 2}` and `{1, 3}`.
    have h02 : ¬ (GraphColoring.Graph diamond).Adj (f 0) (f 2) := fun h =>
      absurd (f.map_rel_iff.mp h) (by decide)
    have h13 : ¬ (GraphColoring.Graph diamond).Adj (f 1) (f 3) := fun h =>
      absurd (f.map_rel_iff.mp h) (by decide)
    have p02 := diamond_nonadj (f 0) (f 2) (fun h => absurd (f.injective h) (by decide)) h02
    have p13 := diamond_nonadj (f 1) (f 3) (fun h => absurd (f.injective h) (by decide)) h13
    have f01 : f 0 ≠ f 1 := fun h => absurd (f.injective h) (by decide)
    have f03 : f 0 ≠ f 3 := fun h => absurd (f.injective h) (by decide)
    have f21 : f 2 ≠ f 1 := fun h => absurd (f.injective h) (by decide)
    have f23 : f 2 ≠ f 3 := fun h => absurd (f.injective h) (by decide)
    rcases p02 with ⟨h0, h2⟩ | ⟨h0, h2⟩ <;> rcases p13 with ⟨h1, h3⟩ | ⟨h1, h3⟩
    · exact f01 (h0.trans h1.symm)
    · exact f03 (h0.trans h3.symm)
    · exact f21 (h2.trans h1.symm)
    · exact f23 (h2.trans h3.symm)
  refine ⟨⟨⟨hwf, by decide, hno4⟩,
    no_ind_cycle_of_card_lt (by decide), rfl⟩, ?_⟩
  let c : Fin 4 → Fin 3
    | 0 => 0
    | 1 => 1
    | 2 => 2
    | 3 => 1
  refine ⟨SimpleGraph.Coloring.mk c ?_⟩
  intro u v huv
  change u ≠ v ∧ ((u.val, v.val) ∈ diamond.2.1 ∨ (v.val, u.val) ∈ diamond.2.1) at huv
  fin_cases u <;> fin_cases v <;>
    simp [c, diamond] at huv ⊢

-- `K_4` is `(C_4, C_5)`-free but not 3-colorable, so it is rejected.
private def clique4 : GraphColoringInstance :=
  (4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)], 3)

private theorem clique4_rejected : threeColorabilityC4C5FreeDec (bitEncode clique4) = false := by
  classical
  simp only [threeColorabilityC4C5FreeDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, ⟨C⟩⟩
  have hinj : Function.Injective C := by
    intro u v huv
    by_contra hne
    have hadj : (GraphColoring.Graph clique4).Adj u v := by
      fin_cases u <;> fin_cases v <;>
        simp_all [clique4, GraphColoring.Graph, Cslib.Complexity.Karp.edgeGraph]
    exact C.valid hadj huv
  have hcard : Fintype.card (Fin 4) ≤ Fintype.card (Fin 3) :=
    Fintype.card_le_of_injective C hinj
  simp only [Fintype.card_fin] at hcard
  omega

-- Induced `C_4` is 3-colorable with `K = 3`, yet rejected because it contains an induced `C_4`.
private def cycle4Inst : GraphColoringInstance :=
  (4, [(0, 1), (1, 2), (2, 3), (0, 3)], 3)

private theorem cycle4_embed :
    (SimpleGraph.cycleGraph 4).IsIndContained (GraphColoring.Graph cycle4Inst) := by
  refine ⟨⟨⟨id, Function.injective_id⟩, ?_⟩⟩
  intro a b
  change (GraphColoring.Graph cycle4Inst).Adj a b ↔ (SimpleGraph.cycleGraph 4).Adj a b
  fin_cases a <;> fin_cases b <;>
    simp [cycle4Inst, GraphColoring.Graph, Cslib.Complexity.Karp.edgeGraph,
      SimpleGraph.cycleGraph_adj] <;> decide

private theorem cycle4_rejected : threeColorabilityC4C5FreeDec (bitEncode cycle4Inst) = false := by
  classical
  simp only [threeColorabilityC4C5FreeDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨⟨⟨-, -, hno4⟩, -, -⟩, -⟩
  exact hno4 cycle4_embed

-- Induced `C_5` is 3-colorable and `C_4`-free with `K = 3`, yet rejected because it contains `C_5`.
private def cycle5Inst : GraphColoringInstance :=
  (5, [(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)], 3)

private theorem cycle5_embed :
    (SimpleGraph.cycleGraph 5).IsIndContained (GraphColoring.Graph cycle5Inst) := by
  refine ⟨⟨⟨id, Function.injective_id⟩, ?_⟩⟩
  intro a b
  change (GraphColoring.Graph cycle5Inst).Adj a b ↔ (SimpleGraph.cycleGraph 5).Adj a b
  fin_cases a <;> fin_cases b <;>
    simp [cycle5Inst, GraphColoring.Graph, Cslib.Complexity.Karp.edgeGraph,
      SimpleGraph.cycleGraph_adj] <;> decide

private theorem cycle5_rejected : threeColorabilityC4C5FreeDec (bitEncode cycle5Inst) = false := by
  classical
  simp only [threeColorabilityC4C5FreeDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨⟨-, hno5, -⟩, -⟩
  exact hno5 cycle5_embed

-- Wrong color bound (`K = 0` or `K = 4`) is rejected.
example : threeColorabilityC4C5FreeDec
    (bitEncode ((0, [], 0) : GraphColoringInstance)) = false := by
  classical
  simp [threeColorabilityC4C5FreeDec, WellFormed]

example : threeColorabilityC4C5FreeDec
    (bitEncode ((3, [(0, 1)], 4) : GraphColoringInstance)) = false := by
  classical
  simp [threeColorabilityC4C5FreeDec, WellFormed]

-- Malformed edge lists (self-loop, reversed or duplicate edge, out-of-range vertex) are rejected.
example : threeColorabilityC4C5FreeDec
    (bitEncode ((2, [(0, 0)], 3) : GraphColoringInstance)) = false := by
  classical
  simp [threeColorabilityC4C5FreeDec, WellFormed, ChromaticNumberHFreeGraphs.WellFormed,
    GraphColoring.WellFormed]

example : threeColorabilityC4C5FreeDec
    (bitEncode ((2, [(0, 1), (1, 0)], 3) : GraphColoringInstance)) = false := by
  classical
  simp [threeColorabilityC4C5FreeDec, WellFormed, ChromaticNumberHFreeGraphs.WellFormed,
    GraphColoring.WellFormed]

example : threeColorabilityC4C5FreeDec
    (bitEncode ((2, [(0, 1), (0, 1)], 3) : GraphColoringInstance)) = false := by
  classical
  simp [threeColorabilityC4C5FreeDec, WellFormed, ChromaticNumberHFreeGraphs.WellFormed,
    GraphColoring.WellFormed]

example : threeColorabilityC4C5FreeDec
    (bitEncode ((2, [(0, 2)], 3) : GraphColoringInstance)) = false := by
  classical
  simp [threeColorabilityC4C5FreeDec, WellFormed, ChromaticNumberHFreeGraphs.WellFormed,
    GraphColoring.WellFormed]

-- Undecodable bitstrings are rejected.
example : threeColorabilityC4C5FreeDec [] = false := by
  have hd : bitDecode (α := GraphColoringInstance) [] = none := rfl
  simp [threeColorabilityC4C5FreeDec, hd]

example : threeColorabilityC4C5FreeDec [true] = false := by
  have hd : bitDecode (α := GraphColoringInstance) [true] = none := rfl
  simp [threeColorabilityC4C5FreeDec, hd]

-- Non-canonical binary encoding of `(5, [], 3)` (using `[true, false]` for `5`) is accepted.
example : threeColorabilityC4C5FreeDec
    (delimit [true, false] ++ delimit [] ++ [true, true]) = true := by
  classical
  have hd : bitDecode (α := GraphColoringInstance)
      (delimit [true, false] ++ delimit [] ++ [true, true]) = some (5, [], 3) := by
    decide
  simp only [threeColorabilityC4C5FreeDec, hd, decide_eq_true_eq]
  have hno4 : ¬ (SimpleGraph.cycleGraph 4).IsIndContained (GraphColoring.Graph (5, [], 3)) := by
    rintro ⟨f⟩
    have h01 : (GraphColoring.Graph (5, [], 3)).Adj (f 0) (f 1) := f.map_rel_iff.mpr (by decide)
    exact absurd h01.2 (by simp)
  have hno5 : ¬ (SimpleGraph.cycleGraph 5).IsIndContained (GraphColoring.Graph (5, [], 3)) := by
    rintro ⟨f⟩
    have h01 : (GraphColoring.Graph (5, [], 3)).Adj (f 0) (f 1) := f.map_rel_iff.mpr (by decide)
    exact absurd h01.2 (by simp)
  refine ⟨⟨⟨⟨by simp, by simp⟩, by decide, hno4⟩, hno5, rfl⟩, ?_⟩
  exact ⟨SimpleGraph.Coloring.mk (fun _ => 0) (fun {_ _} h => absurd h.2 (by simp))⟩

-- Extracting the polynomial-time verifier from `threeColorabilityC4C5Free_mem_NP`.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode diamond).length ∧
      R (bitEncode diamond, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode cycle4Inst).length →
      R (bitEncode cycle4Inst, w) = false) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode cycle5Inst).length →
      R (bitEncode cycle5Inst, w) = false) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode clique4).length →
      R (bitEncode clique4, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := threeColorabilityC4C5Free_mem_NP
  refine ⟨p, R, hR, (h _).mp diamond_accepted, fun w hw => ?_, fun w hw => ?_, fun w hw => ?_⟩
  · cases hr : R (bitEncode cycle4Inst, w) with
    | false => rfl
    | true => exact absurd ((h _).mpr ⟨w, hw, hr⟩) (by rw [cycle4_rejected]; decide)
  · cases hr : R (bitEncode cycle5Inst, w) with
    | false => rfl
    | true => exact absurd ((h _).mpr ⟨w, hw, hr⟩) (by rw [cycle5_rejected]; decide)
  · cases hr : R (bitEncode clique4, w) with
    | false => rfl
    | true => exact absurd ((h _).mpr ⟨w, hw, hr⟩) (by rw [clique4_rejected]; decide)

end CSLibExtTest.Complexity.NPComplete.ThreeColorabilityC4C5Free

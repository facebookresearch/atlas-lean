/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.IndependentDominatingSetBipartiteHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.SATComplete

/-!
# Tests for SAT reducing to INDEPENDENT DOMINATING SET on bipartite graphs

Tests covered in this file:
- Public statement check for `satDec_polyManyOneRed_independentDominatingSetBipartite` and
  NP-hardness transfer via `Cslib.Complexity.NPHard.of_polyManyOneRed`.
- Boundary probes on `independentDominatingSetBipartiteDec`: single edge `(2, [(0, 1)], 1)`
  accepted, three-vertex path `(3, [(0, 1), (1, 2)], 1)` accepted, two-edge matching
  `(4, [(0, 1), (2, 3)], 1)` rejected, and non-bipartite triangle
  `(3, [(0, 1), (1, 2), (0, 2)], 1)` rejected.
-/

namespace CSLibExtTest.Complexity.NPComplete.IndependentDominatingSetBipartiteHardness

open MetaMathlibExt.BitstringEncoding (bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete
open MetaMathlibExt.Complexity.NPComplete.IndependentDominatingSet
open MetaMathlibExt.Complexity.NPComplete.IndependentDominatingSetBipartite

/-- The proved reduction gives a polynomial-time many-one reduction from SAT and NP-hardness. -/
example :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec independentDominatingSetBipartiteDec ∧
    Cslib.Complexity.NPHard independentDominatingSetBipartiteDec :=
  ⟨satDec_polyManyOneRed_independentDominatingSetBipartite,
    Cslib.Complexity.NPHard.of_polyManyOneRed
      MetaMathlibExt.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_independentDominatingSetBipartite⟩

/-- A single edge has an independent dominating set of size `1`. -/
example :
    independentDominatingSetBipartiteDec
      (bitEncode ((2, [(0, 1)], 1) : IndependentDominatingSetInstance)) = true := by
  simp only [independentDominatingSetBipartiteDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨⟨by decide, by decide⟩, ⟨SimpleGraph.Coloring.mk (fun v => v) ?_⟩, by decide⟩,
    ⟨{(0 : Fin 2)}, by decide, ?_, ?_⟩⟩
  · intro u v h
    fin_cases u <;> fin_cases v <;>
      simp [DominatingSet.Graph, Cslib.Complexity.Karp.edgeGraph] at h ⊢
  · intro v
    fin_cases v
    · exact Or.inl (by decide)
    · exact Or.inr ⟨0, by decide, by
        simp [IndependentDominatingSet.Graph, Cslib.Complexity.Karp.edgeGraph]⟩
  · intro u hu v hv hne
    fin_cases u <;> fin_cases v <;> simp at hu hv hne

/-- The three-vertex path `0 - 1 - 2` is bipartite and dominated by `{1}`. -/
example :
    independentDominatingSetBipartiteDec
      (bitEncode ((3, [(0, 1), (1, 2)], 1) : IndependentDominatingSetInstance)) = true := by
  simp only [independentDominatingSetBipartiteDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨⟨by decide, by decide⟩,
    ⟨SimpleGraph.Coloring.mk (fun v : Fin 3 => if v = 1 then (1 : Fin 2) else 0) ?_⟩, by decide⟩,
    ⟨{(1 : Fin 3)}, by decide, ?_, ?_⟩⟩
  · intro u v h
    fin_cases u <;> fin_cases v <;>
      simp [DominatingSet.Graph, Cslib.Complexity.Karp.edgeGraph] at h ⊢
  · intro v
    fin_cases v
    · exact Or.inr ⟨1, by decide, by
        simp [IndependentDominatingSet.Graph, Cslib.Complexity.Karp.edgeGraph]⟩
    · exact Or.inl (by decide)
    · exact Or.inr ⟨1, by decide, by
        simp [IndependentDominatingSet.Graph, Cslib.Complexity.Karp.edgeGraph]⟩
  · intro u hu v hv hne
    fin_cases u <;> fin_cases v <;> simp at hu hv hne

/-- Two disjoint edges need at least two dominating vertices, so bound `1` is rejected. -/
example :
    independentDominatingSetBipartiteDec
      (bitEncode ((4, [(0, 1), (2, 3)], 1) : IndependentDominatingSetInstance)) = false := by
  simp only [independentDominatingSetBipartiteDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨_, S, hcard, hdom, _⟩
  change S.card ≤ 1 at hcard
  have h0 : (0 : Fin 4) ∈ S ∨ (1 : Fin 4) ∈ S := by
    rcases hdom 0 with h | ⟨u, hu, hadj⟩
    · exact Or.inl h
    · fin_cases u <;>
        simp [IndependentDominatingSet.Graph, Cslib.Complexity.Karp.edgeGraph] at hadj
      exact Or.inr hu
  have h2 : (2 : Fin 4) ∈ S ∨ (3 : Fin 4) ∈ S := by
    rcases hdom 2 with h | ⟨u, hu, hadj⟩
    · exact Or.inl h
    · fin_cases u <;>
        simp [IndependentDominatingSet.Graph, Cslib.Complexity.Karp.edgeGraph] at hadj
      exact Or.inr hu
  rcases h0 with ha | ha <;> rcases h2 with hb | hb <;>
    (have hle : ({_, _} : Finset (Fin 4)).card ≤ S.card :=
      Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩)
     simp at hle; omega)

/-- A triangle is not bipartite, so it is rejected even with a dominating vertex. -/
example :
    independentDominatingSetBipartiteDec
      (bitEncode ((3, [(0, 1), (1, 2), (0, 2)], 1) : IndependentDominatingSetInstance)) = false := by
  simp only [independentDominatingSetBipartiteDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨⟨_, ⟨c⟩, _⟩, _⟩
  have h01 : c 0 ≠ c 1 := c.valid (by
    simp [DominatingSet.Graph, Cslib.Complexity.Karp.edgeGraph])
  have h12 : c 1 ≠ c 2 := c.valid (by
    simp [DominatingSet.Graph, Cslib.Complexity.Karp.edgeGraph])
  have h02 : c 0 ≠ c 2 := c.valid (by
    simp [DominatingSet.Graph, Cslib.Complexity.Karp.edgeGraph])
  have hc0 : (c 0).val < 2 := (c 0).isLt
  have hc1 : (c 1).val < 2 := (c 1).isLt
  have hc2 : (c 2).val < 2 := (c 2).isLt
  have n01 : (c 0).val ≠ (c 1).val := fun h => h01 (Fin.ext h)
  have n12 : (c 1).val ≠ (c 2).val := fun h => h12 (Fin.ext h)
  have n02 : (c 0).val ≠ (c 2).val := fun h => h02 (Fin.ext h)
  omega

end CSLibExtTest.Complexity.NPComplete.IndependentDominatingSetBipartiteHardness

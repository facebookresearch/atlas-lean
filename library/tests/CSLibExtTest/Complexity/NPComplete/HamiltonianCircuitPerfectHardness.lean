/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.HamiltonianCircuitPerfectHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for SAT reduces to HAMILTONIAN CIRCUIT for perfect graphs

Verifies NP-hardness via the reduction, reduction outputs on satisfiable, unsatisfiable, and
malformed inputs, and problem-specific boundary instances: the 5-cycle (Hamiltonian but not
perfect) and the 2-vertex edge (below the 3-vertex minimum).
-/

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitPerfect

open SimpleGraph Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.BitstringEncoding (bitDecode_bitEncode bitEncode)
open HamiltonianCycleUndirected
  (HamiltonianCycleUndirectedInstance Graph HamiltonianCycleUndirectedFeasible)
open MathlibExt.Combinatorics.SimpleGraph.PerfectGraphWanted (IsPerfect)

/-- Combining the reduction with SAT hardness yields NP-hardness of HAMILTONIAN CIRCUIT for
perfect graphs. -/
example : Cslib.Complexity.NPHard hamiltonianCircuitPerfectDec :=
  Cslib.Complexity.NPHard.of_polyManyOneRed
    Cslib.Complexity.CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_hamiltonianCircuitPerfect

/-- The reduction preserves acceptance on a 2-variable satisfiable CNF, a 1-variable contradictory
CNF, and a malformed bit string. -/
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    hamiltonianCircuitPerfectDec (f (encodeCNF [[(0, true), (1, false)], [(0, false), (1, true)]])) =
      true ∧
    hamiltonianCircuitPerfectDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    hamiltonianCircuitPerfectDec (f [true]) = false := by
  obtain ⟨f, hf, hred⟩ := satDec_polyManyOneRed_hamiltonianCircuitPerfect
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← hred, satDec_encodeCNF]
    refine ⟨fun _ => true, ?_⟩
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨0, true, by simp, rfl⟩
    · exact ⟨1, true, by simp, rfl⟩
  · rw [← hred, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    obtain ⟨x₁, b₁, hl₁, hv₁⟩ := hv [(0, true)] (by simp)
    obtain ⟨x₂, b₂, hl₂, hv₂⟩ := hv [(0, false)] (by simp)
    simp only [List.mem_singleton, Prod.mk.injEq] at hl₁ hl₂
    rcases hl₁ with ⟨rfl, rfl⟩
    rcases hl₂ with ⟨rfl, rfl⟩
    exact absurd (hv₁.symm.trans hv₂) (by decide)
  · rw [← hred]
    exact satDec_of_decodeCNF_eq_none rfl

/-- The 5-cycle is Hamiltonian but not perfect (`chromaticNumber = 3 ≠ 2 = cliqueNum`), so it is
rejected by `hamiltonianCircuitPerfectDec`. -/
private abbrev cycle5 : HamiltonianCycleUndirectedInstance :=
  (5, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)])

private theorem cycle5_not_perfect : ¬ IsPerfect (Graph cycle5) := by
  intro hperf
  have h := hperf Set.univ
  have hcol2 : ¬ (Graph cycle5).Colorable 2 := by
    rintro ⟨c⟩
    have h01 : c 0 ≠ c 1 := c.valid (by simp [Graph, cycle5, Cslib.Complexity.Karp.edgeGraph])
    have h12 : c 1 ≠ c 2 := c.valid (by simp [Graph, cycle5, Cslib.Complexity.Karp.edgeGraph])
    have h23 : c 2 ≠ c 3 := c.valid (by simp [Graph, cycle5, Cslib.Complexity.Karp.edgeGraph])
    have h34 : c 3 ≠ c 4 := c.valid (by simp [Graph, cycle5, Cslib.Complexity.Karp.edgeGraph])
    have h40 : c 4 ≠ c 0 := c.valid (by simp [Graph, cycle5, Cslib.Complexity.Karp.edgeGraph])
    have h0 := (c 0).isLt
    have h1 := (c 1).isLt
    have h2 := (c 2).isLt
    have h3 := (c 3).isLt
    have h4 := (c 4).isLt
    simp only [ne_eq, Fin.ext_iff] at h01 h12 h23 h34 h40
    omega
  have hclq2 : ((Graph cycle5).induce Set.univ).cliqueNum ≤ 2 := by
    have hadj5 : ∀ x y : Fin 5, (Graph cycle5).Adj x y →
        (x.val + 1) % 5 = y.val ∨ (y.val + 1) % 5 = x.val := by
      intro x y hxy
      rw [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at hxy
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hxy
      rcases hxy.2 with (h | h | h | h | h) | (h | h | h | h | h) <;> omega
    by_contra hlt
    push Not at hlt
    obtain ⟨K, hK⟩ := SimpleGraph.exists_isNClique_cliqueNum
      (G := (Graph cycle5).induce Set.univ)
    have hcard : 3 ≤ K.card := by rw [hK.card_eq]; omega
    obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ :=
      Finset.two_lt_card_iff.mp (by omega : 2 < K.card)
    have h1 := hadj5 a.val b.val (hK.isClique ha hb hab)
    have h2 := hadj5 a.val c.val (hK.isClique ha hc hac)
    have h3 := hadj5 b.val c.val (hK.isClique hb hc hbc)
    have ha5 := a.val.isLt
    have hb5 := b.val.isLt
    have hc5 := c.val.isLt
    omega
  have hchi_le : ((Graph cycle5).induce Set.univ).chromaticNumber ≤ 2 := by
    rw [h]
    exact_mod_cast hclq2
  have hind_col : ((Graph cycle5).induce Set.univ).Colorable 2 :=
    SimpleGraph.chromaticNumber_le_iff_colorable.mp hchi_le
  apply hcol2
  exact hind_col.of_hom ⟨fun v => ⟨v, Set.mem_univ v⟩, fun hadj => hadj⟩

example : hamiltonianCircuitPerfectDec (bitEncode cycle5) = false := by
  simp only [hamiltonianCircuitPerfectDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨hw, _⟩
  exact cycle5_not_perfect hw.2

/-- A 2-vertex complete graph is rejected because a Hamiltonian circuit requires at least three
vertices. -/
example : hamiltonianCircuitPerfectDec
    (bitEncode ((2, [(0, 1)]) : HamiltonianCycleUndirectedInstance)) = false := by
  simp only [hamiltonianCircuitPerfectDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨_, hfeas⟩
  have h3 : 3 ≤ 2 := hfeas.1
  omega

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitPerfect

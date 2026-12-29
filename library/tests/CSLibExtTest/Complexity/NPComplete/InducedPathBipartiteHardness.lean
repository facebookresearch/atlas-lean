/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.InducedPathBipartiteHardness
import CSLibExt.Complexity.NPComplete.InducedPathBipartiteMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.SATComplete

namespace MetaMathlibExt.Complexity.NPComplete.InducedPathBipartite

open SimpleGraph
open MetaMathlibExt.Complexity.NPComplete.InducedPath (InducedPathInstance InducedPathFeasible)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The public reduction theorem has the required type. -/
example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec inducedPathBipartiteDec :=
  satDec_polyManyOneRed_inducedPathBipartite

/-- Combining membership in NP and the reduction from SAT gives NP-completeness. -/
example : Cslib.Complexity.NPComplete inducedPathBipartiteDec :=
  Cslib.Complexity.NPComplete.mk inducedPathBipartite_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      MetaMathlibExt.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_inducedPathBipartite)

/-- The degenerate single-vertex instance with `K = 1` is accepted. -/
example : inducedPathBipartiteDec (bitEncode ((1, [], 1) : InducedPathInstance)) = true := by
  have hw : WellFormed (1, [], 1) :=
    ⟨by unfold InducedPath.WellFormed; decide,
      ⟨Coloring.mk (fun _ => 0) fun {u v} h => by
        simp [InducedPath.Graph, Cslib.Complexity.Karp.edgeGraph] at h⟩⟩
  have hf : InducedPathFeasible (1, [], 1) :=
    ⟨1, le_rfl, ⟨{ toFun := id
                   inj' := fun _ _ h => h
                   map_rel_iff' := by
                     intro a b; fin_cases a; fin_cases b
                     simp [InducedPath.Graph, Cslib.Complexity.Karp.edgeGraph] }⟩⟩
  simp [inducedPathBipartiteDec, bitDecode_bitEncode, hw, hf]

/-- Padded isolated vertices still allow a path on one vertex. -/
example : inducedPathBipartiteDec (bitEncode ((2, [], 1) : InducedPathInstance)) = true := by
  have hw : WellFormed (2, [], 1) :=
    ⟨by unfold InducedPath.WellFormed; decide,
      ⟨Coloring.mk (fun _ => 0) fun {u v} h => by
        simp [InducedPath.Graph, Cslib.Complexity.Karp.edgeGraph] at h⟩⟩
  have hf : InducedPathFeasible (2, [], 1) :=
    ⟨1, le_rfl, ⟨{ toFun := fun _ => 0
                   inj' := fun a b _ => Subsingleton.elim a b
                   map_rel_iff' := by
                     intro a b; fin_cases a; fin_cases b
                     simp [InducedPath.Graph, Cslib.Complexity.Karp.edgeGraph] }⟩⟩
  simp [inducedPathBipartiteDec, bitDecode_bitEncode, hw, hf]

/-- The 1-subdivision of a triangle is a 6-cycle, which is bipartite and has an induced path on
five vertices (`0 - 3 - 1 - 4 - 2`). -/
private abbrev subdivTriangle : InducedPathInstance :=
  (6, [(0, 3), (1, 3), (1, 4), (2, 4), (2, 5), (0, 5)], 5)

example : inducedPathBipartiteDec (bitEncode subdivTriangle) = true := by
  have hw : WellFormed subdivTriangle := by
    refine ⟨by unfold InducedPath.WellFormed; decide,
      ⟨Coloring.mk (fun v => if v.val < 3 then 0 else 1) ?_⟩⟩
    intro u v h
    rw [InducedPath.Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at h
    rcases h.2 with h | h <;> simp only [subdivTriangle, List.mem_cons, List.not_mem_nil,
      or_false, Prod.mk.injEq] at h <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
  let f : Fin 5 → Fin 6
    | 0 => 0
    | 1 => 3
    | 2 => 1
    | 3 => 4
    | 4 => 2
  have hf : InducedPathFeasible subdivTriangle :=
    ⟨5, le_rfl, ⟨{ toFun := f
                   inj' := by intro a b; fin_cases a <;> fin_cases b <;> decide
                   map_rel_iff' := by
                     intro a b
                     fin_cases a <;> fin_cases b <;>
                       simp [f, pathGraph_adj, subdivTriangle, InducedPath.Graph,
                         Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] <;>
                       decide }⟩⟩
  simp [inducedPathBipartiteDec, bitDecode_bitEncode, hw, hf]

/-- The 1-subdivision of the claw `K_{1,3}` is bipartite on seven vertices and has no induced path
on seven vertices, because three vertices have degree one. -/
private abbrev subdivClaw : InducedPathInstance :=
  (7, [(0, 4), (1, 4), (0, 5), (2, 5), (0, 6), (3, 6)], 7)

example : WellFormed subdivClaw ∧ inducedPathBipartiteDec (bitEncode subdivClaw) = false := by
  have hw : WellFormed subdivClaw := by
    refine ⟨by unfold InducedPath.WellFormed; decide,
      ⟨Coloring.mk (fun v => if v.val < 4 then 0 else 1) ?_⟩⟩
    intro u v h
    rw [InducedPath.Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at h
    rcases h.2 with h | h <;> simp only [subdivClaw, List.mem_cons, List.not_mem_nil,
      or_false, Prod.mk.injEq] at h <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
  refine ⟨hw, ?_⟩
  have hnf : ¬ InducedPathFeasible subdivClaw := by
    rintro ⟨m, hm, ⟨f⟩⟩
    change 7 ≤ m at hm
    have hle : m ≤ 7 := by simpa using Fintype.card_le_of_injective f f.injective
    have hm7 : m = 7 := by omega
    subst hm7
    have hsurj : Function.Surjective f := Finite.surjective_of_injective f.injective
    obtain ⟨a, ha⟩ := hsurj 1
    obtain ⟨b, hb⟩ := hsurj 2
    obtain ⟨c, hc⟩ := hsurj 3
    have hab : a ≠ b := fun h => by have := ha.symm.trans (h ▸ hb); exact absurd this (by decide)
    have hac : a ≠ c := fun h => by have := ha.symm.trans (h ▸ hc); exact absurd this (by decide)
    have hbc : b ≠ c := fun h => by have := hb.symm.trans (h ▸ hc); exact absurd this (by decide)
    have inner (k : Fin 7) (hk0 : k.val ≠ 0) (hk6 : k.val ≠ 6) (t : Fin 7)
        (huniq : ∀ u : Fin 7, (InducedPath.Graph subdivClaw).Adj (f k) u → u = t) : False := by
      have h1 := f.map_rel_iff.mpr (show (pathGraph 7).Adj k ⟨k.val - 1, by omega⟩ by
        simp [pathGraph_adj]; omega)
      have h2 := f.map_rel_iff.mpr (show (pathGraph 7).Adj k ⟨k.val + 1, by omega⟩ by
        simp [pathGraph_adj])
      have heq := congrArg Fin.val (f.injective ((huniq _ h1).trans (huniq _ h2).symm))
      dsimp only at heq
      omega
    have u1 : ∀ u : Fin 7, (InducedPath.Graph subdivClaw).Adj 1 u → u = 4 := by
      intro u hu
      rw [InducedPath.Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at hu
      rcases hu.2 with h | h <;> simp [subdivClaw] at h
      exact Fin.ext h
    have u2 : ∀ u : Fin 7, (InducedPath.Graph subdivClaw).Adj 2 u → u = 5 := by
      intro u hu
      rw [InducedPath.Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at hu
      rcases hu.2 with h | h <;> simp [subdivClaw] at h
      exact Fin.ext h
    have u3 : ∀ u : Fin 7, (InducedPath.Graph subdivClaw).Adj 3 u → u = 6 := by
      intro u hu
      rw [InducedPath.Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at hu
      rcases hu.2 with h | h <;> simp [subdivClaw] at h
      exact Fin.ext h
    by_cases ha' : a.val ≠ 0 ∧ a.val ≠ 6
    · exact inner a ha'.1 ha'.2 4 (by simpa [ha] using u1)
    by_cases hb' : b.val ≠ 0 ∧ b.val ≠ 6
    · exact inner b hb'.1 hb'.2 5 (by simpa [hb] using u2)
    by_cases hc' : c.val ≠ 0 ∧ c.val ≠ 6
    · exact inner c hc'.1 hc'.2 6 (by simpa [hc] using u3)
    have : a.val = b.val ∨ a.val = c.val ∨ b.val = c.val := by omega
    rcases this with h | h | h
    · exact hab (Fin.ext h)
    · exact hac (Fin.ext h)
    · exact hbc (Fin.ext h)
  simp [inducedPathBipartiteDec, bitDecode_bitEncode, hnf]

/-- The empty bitstring does not decode and is rejected. -/
example : inducedPathBipartiteDec [] = false := by
  have h : bitDecode (α := InducedPathInstance) [] = none := rfl
  simp [inducedPathBipartiteDec, h]

/-- Malformed instances (self-loop, `K > n`) are rejected. -/
example : inducedPathBipartiteDec (bitEncode ((2, [(0, 0)], 1) : InducedPathInstance)) = false := by
  have h : ¬ WellFormed (2, [(0, 0)], 1) := fun hw =>
    absurd hw.1 (by unfold InducedPath.WellFormed; decide)
  simp [inducedPathBipartiteDec, bitDecode_bitEncode, h]

example : inducedPathBipartiteDec (bitEncode ((2, [(0, 1)], 3) : InducedPathInstance)) = false := by
  have h : ¬ WellFormed (2, [(0, 1)], 3) := fun hw =>
    absurd hw.1 (by unfold InducedPath.WellFormed; decide)
  simp [inducedPathBipartiteDec, bitDecode_bitEncode, h]

end MetaMathlibExt.Complexity.NPComplete.InducedPathBipartite

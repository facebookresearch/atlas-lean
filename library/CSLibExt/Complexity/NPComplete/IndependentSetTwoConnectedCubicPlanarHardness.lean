/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.IndependentSetTwoConnectedCubicPlanarDefs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.NPComplete.CubicTile.HamiltonianHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.Hardness
import CSLibExt.Computability.Complexity.SatVerifierTM
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

/-!
# SAT reduces to INDEPENDENT SET on 2-connected cubic planar graphs

The decision problem `independentSetTwoConnectedCubicPlanarDec` has a polynomial-time many-one
reduction from SAT.
-/

namespace MetaMathlibExt.Complexity.NPComplete.IndependentSetTwoConnectedCubicPlanar

open MetaMathlibExt.BitstringEncoding

-- A Hamiltonian cycle started at `v` and with its first vertex dropped runs through every other
-- vertex once and ends at `v`; dropping that last `v` leaves a walk whose vertices are exactly
-- those different from `v`, so the graph stays connected when `v` is deleted.
private theorem isVertexConnected_two_of_isHamiltonian {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsHamiltonian) (hcard : 2 < Fintype.card V) :
    G.IsVertexConnected 2 := by
  obtain ⟨a, c, hc⟩ := hG (by omega)
  refine SimpleGraph.isVertexConnected_two_iff.mpr ⟨hcard, hc.connected, fun v => ?_⟩
  have hr := hc.rotate (hc.mem_support v)
  set r := c.rotate v (hc.mem_support v)
  have htail := hr.isHamiltonian_tail
  have hlen : r.tail.length + 1 = Fintype.card V := htail.length_add_one_eq
  have hnil : ¬ r.tail.Nil := by
    rw [← SimpleGraph.Walk.length_eq_zero_iff]
    omega
  have hsplit := r.tail.dropLast_support_concat
  have hnodup : r.tail.support.Nodup := htail.isPath.support_nodup
  have hset : {x | x ∈ r.tail.dropLast.support} = (↑({v} : Finset V) : Set V)ᶜ := by
    ext x
    rw [Set.mem_ofPred_eq, SimpleGraph.Walk.support_dropLast hnil, Finset.coe_singleton,
      Set.mem_compl_iff, Set.mem_singleton_iff]
    constructor
    · rintro hx rfl
      rw [← hsplit] at hnodup
      exact List.disjoint_of_nodup_append hnodup hx (List.mem_singleton_self _)
    · intro hx
      have hmem : x ∈ r.tail.support.dropLast ++ [v] := by
        rw [hsplit]
        exact htail.mem_support x
      rcases List.mem_append.mp hmem with h | h
      · exact h
      · exact absurd (List.mem_singleton.mp h) hx
  rw [← hset]
  exact r.tail.dropLast.connected_induce_support

-- The graphs of the cubic Hamiltonian planar reduction have more than two vertices: a vertex of
-- degree three has three neighbours besides itself.
private theorem wellFormed_of_cubicHamiltonianPlanar
    {i : IndependentSetCubicHamiltonianPlanar.IndependentSetCubicHamiltonianPlanarInstance}
    (hw : IndependentSetCubicHamiltonianPlanar.WellFormed i) : WellFormed i := by
  classical
  obtain ⟨hs, hreg, hham, hplanar, hK, hKn⟩ := hw
  have hn : 0 < i.1 := lt_of_lt_of_le hK hKn
  have hdeg := (IndependentSetCubicHamiltonianPlanar.Graph i).degree_lt_card_verts
    (⟨0, hn⟩ : Fin i.1)
  rw [Fintype.card_fin] at hdeg
  have h3 : (IndependentSetCubicHamiltonianPlanar.Graph i).degree ⟨0, hn⟩ = 3 := by
    convert hreg.degree_eq ⟨0, hn⟩
  have hcard : 2 < Fintype.card (Fin i.1) := by rw [Fintype.card_fin]; omega
  exact ⟨hs, isVertexConnected_two_of_isHamiltonian hham hcard, hreg, hplanar, hK, hKn⟩

-- The reduction of `IndependentSetCubicHamiltonianPlanar` already outputs well-formed instances of
-- this problem, and both problems ask the same question of the same instance.
private theorem agree (w : List Bool) :
    IndependentSetCubicHamiltonianPlanar.independentSetCubicHamiltonianPlanarDec
        (CubicTile.denseMap w) =
      independentSetTwoConnectedCubicPlanarDec (CubicTile.denseMap w) := by
  obtain ⟨hm, hn, -⟩ := CubicTile.denseGrid_spec w
  have hw := IndependentSetCubicHamiltonianPlanar.grid_wellFormed hm hn (CubicTile.denseGrid w).2.2
  simp only [CubicTile.denseMap,
    IndependentSetCubicHamiltonianPlanar.independentSetCubicHamiltonianPlanarDec,
    independentSetTwoConnectedCubicPlanarDec, bitDecode_bitEncode]
  exact decide_eq_decide.mpr ⟨fun h => ⟨wellFormed_of_cubicHamiltonianPlanar hw, h.2⟩,
    fun h => ⟨hw, h.2⟩⟩

/-- **SAT reduces to INDEPENDENT SET on 2-connected cubic planar graphs.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT20]; Mohar (2001), Theorem
4.1(a). -/
public theorem satDec_polyManyOneRed_independentSetTwoConnectedCubicPlanar :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec independentSetTwoConnectedCubicPlanarDec :=
  (Cslib.Complexity.CookLevin.Hardness.denseSatDec_npHard _
    Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP).trans
      ⟨CubicTile.denseMap, CubicTile.polyDenseMap, fun w =>
        (IndependentSetCubicHamiltonianPlanar.denseMap_correct w).trans (agree w)⟩

end MetaMathlibExt.Complexity.NPComplete.IndependentSetTwoConnectedCubicPlanar

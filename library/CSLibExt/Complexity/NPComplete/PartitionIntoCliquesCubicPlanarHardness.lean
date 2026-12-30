/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesCubicPlanarDefs
import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesCubicPlanarHardness.Emit
import MathlibExt.Combinatorics.Graph.FiveColorDrawing
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.Hardness
import CSLibExt.Computability.Complexity.Karp.ThreeSatComplete

/-!
# SAT reduces to clique partition on planar cubic graphs

The reduction first pads dense clauses into a rectangular incidence array. The local
independent set bounds force all cells to carry consistent signals. A triangle of ports
then replaces every vertex, with a shared center for each edge. Absorbing an entire
triangle into center cliques saves one block, exactly for an independent set.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesCubicPlanar

open Hardness MetaMathlibExt.BitstringEncoding
open DominatingSetPartialGrid.Construction (paddedBits)
open DominatingSetPartialGrid.PadDense
open Cslib.Complexity Cslib.Complexity.DenseSAT Cslib.Complexity.Karp

/-- SAT reduces in polynomial time to any bitstring decision problem that accepts the
canonical encoding of each well-formed cubic planar clique partition instance exactly when
its vertices can be partitioned into at most the given number of cliques. -/
public theorem satDec_polyManyOneRed_of_feasible (L : DecisionProblem)
    (hL : ∀ i, WellFormed i → (L (bitEncode i) = true ↔
      PartitionIntoCliques.PartitionIntoCliquesFeasible i)) :
    PolyManyOneRed Cslib.CookLevin.satDec L := by
  classical
  refine satDec_polyManyOneRed_sat3Dec.trans ?_
  refine (Cslib.Complexity.CookLevin.Hardness.denseSatDec_npHard
    sat3Dec sat3Dec_npComplete.1).trans ?_
  obtain ⟨emit, hp, hnil, he⟩ := exists_emitter
  refine ⟨emit ∘ padDense, isPolyTime_padDense.comp hp, fun w => ?_⟩
  rw [Bool.eq_iff_iff, denseSatDec, decide_eq_true_eq]
  change (∃ a, cnfSat (decodeCNF w) a) ↔ L (emit (padDense w))
  by_cases h : decodeCNF w = []
  · rw [show padDense w = [] by simp [padDense, h], hnil, hL yes yes_spec.1]
    exact ⟨fun _ => yes_spec.2, fun _ => ⟨[], by simp [cnfSat, h]⟩⟩
  obtain ⟨hm, hn⟩ := decodeCNF_nonempty_length (w := w) (by simp [h])
  let m := (decodeCNF w).length
  let n := w.length / 2
  let bits := paddedBits n (decodeCNF w)
  obtain ⟨i, c, b, d, a, hout, hwf, ⟨e⟩, hb⟩ := he m n bits hm hn
  let _ : Nonempty (Node m n) := ⟨((⟨0, hm⟩, ⟨0, by omega⟩), 0)⟩
  have hplan := MetaMathlibExt.FiveColor.planar_of_injective_hom
    (planar_full a d (drawn_core a (drawn_tiled m n bits))) e.toHom e.injective
  have hreg : (PartitionIntoCliques.Graph i).IsRegularOfDegree 3 := fun v =>
    (e.degree_eq v).symm.trans (cubic a d (e v))
  have hi : WellFormed i := ⟨hwf, hplan, hreg⟩
  have hk : quota m n ≤ Fintype.card (Node m n) := by
    simp only [Node, Site, Fintype.card_prod, Fintype.card_fin, quota]
    exact Nat.mul_le_mul_left _ (by decide)
  have hpadded : padDense w = List.replicate n true ++ false ::
      (List.replicate m true ++ false :: bits) := by simp [padDense, h, m, n, bits]
  rw [hpadded, hout, hL i hi, feasible_iff a hk e hb, tiled_iff,
    accepts_iff hm hn (decodeCNF_clause_length_le w)]

/-- **SAT reduces to PARTITION INTO CLIQUES on planar cubic graphs.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Cerioli, Faria, Ferreira, Martinhon, Protti and Reed
(2008); Garey and Johnson (1979), [GT15]. -/
public theorem satDec_polyManyOneRed_partitionIntoCliquesCubicPlanar :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec partitionIntoCliquesCubicPlanarDec := by
  classical
  apply satDec_polyManyOneRed_of_feasible
  intro i hi
  rw [partitionIntoCliquesCubicPlanarDec, bitDecode_bitEncode, decide_eq_true_eq,
    and_iff_right hi]

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesCubicPlanar

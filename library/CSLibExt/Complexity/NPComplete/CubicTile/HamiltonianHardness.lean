/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CubicTile.DenseGrid
public import CSLibExt.Complexity.NPComplete.CubicTile.GridGraph
public import CSLibExt.Complexity.NPComplete.IndependentSetCubicHamiltonianPlanarDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.DenseSATInNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.Hardness
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# SAT reduces to independent set on cubic Hamiltonian planar graphs

Pass from SAT to dense SAT, then pad the decoded formula to a nonempty
rectangle. Every grid cell contributes 26376 vertices to the output and
9179 to the threshold. The Hamiltonian cycle follows the block order
and the slots at its vertices give a perfect matching drawn on two pages.
An independent set reaching the threshold is equivalent to consistent
signals on the grid, and hence to satisfiability of the formula.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.IndependentSetCubicHamiltonianPlanar

open CubicTile
open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity Cslib.Complexity.DenseSAT

/-- For positive height and width, the emitted edge list has no repetitions
or loops, the graph is cubic, Hamiltonian and planar, and the threshold
lies between one and the number of vertices. -/
theorem grid_wellFormed {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (bits : List Bool) :
    WellFormed (instanceOf m n bits) := by
  have hp := Nat.mul_pos hm hn
  refine ⟨⟨nodup_edges m n bits, ?_⟩, cubic hm hn bits, hamiltonian hm hn bits,
    planar_gridGraph hm hn bits, Nat.mul_pos hp (by decide), ?_⟩
  · rintro ⟨a, b⟩ he
    obtain ⟨ha, hb, hl, _⟩ := mem_edges.mp he
    exact ⟨ha, hb, hl.ne, fun hr => hl.asymm (mem_edges.mp hr).2.2.1⟩
  · change m * n * 9179 ≤ 26376 * (m * n)
    omega

/-- The dense SAT decision agrees with the target decision on the encoded
grid graph for every bit string, including empty and unfinished formulas. -/
theorem denseMap_correct (w : List Bool) :
    denseSatDec w = independentSetCubicHamiltonianPlanarDec (denseMap w) := by
  obtain ⟨hm, hn, hs⟩ := denseGrid_spec w
  rw [Bool.eq_iff_iff, denseSatDec, independentSetCubicHamiltonianPlanarDec, denseMap,
    bitDecode_bitEncode]
  simp only [decide_eq_true_eq, and_iff_right (grid_wellFormed hm hn _)]
  exact hs.symm.trans (feasible_iff hm hn _).symm

/-- **SAT reduces to INDEPENDENT SET on cubic Hamiltonian planar graphs.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT20]; Fleischner, Sabidussi and
Sarvanov (2010). -/
public theorem satDec_polyManyOneRed_independentSetCubicHamiltonianPlanar :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec independentSetCubicHamiltonianPlanarDec :=
  (Cslib.Complexity.CookLevin.Hardness.denseSatDec_npHard _
    Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP).trans
      ⟨denseMap, polyDenseMap, denseMap_correct⟩

end MetaMathlibExt.Complexity.NPComplete.IndependentSetCubicHamiltonianPlanar

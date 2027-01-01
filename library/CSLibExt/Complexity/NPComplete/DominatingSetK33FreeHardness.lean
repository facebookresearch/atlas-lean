/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DominatingSetK33FreeDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DominatingSetPartialGrid.Correctness
import CSLibExt.Complexity.NPComplete.DominatingSetPartialGrid.EmitGrid
import CSLibExt.Complexity.NPComplete.DominatingSetPartialGrid.PadDense
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.Hardness
import CSLibExt.Computability.Complexity.SatVerifierTM
import MathlibExt.Combinatorics.Graph.FiveColorDrawing
import MathlibExt.Combinatorics.SimpleGraph.PlanarK33
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Order.SuccPred.Int
import Mathlib.Tactic.Linarith

/-!
# SAT reduces to DOMINATING SET for K₃,₃-free graphs

This module proves `satDec_polyManyOneRed_dominatingSetK33Free`. The reduction maps to the
partial-grid instances of `CSLibExt.Complexity.NPComplete.DominatingSetPartialGrid.Construction`.
Their graphs are subgraphs of the square lattice, which is planar, and a planar graph contains no
subdivision of `K₃,₃` (`SimpleGraph.IsPlanar.not_subdivision_K33`).
-/

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetK33Free

open SimpleGraph BitstringEncoding Cslib.Complexity
open DominatingSet (DominatingSetInstance DominatingSetFeasible Graph)
open DominatingSetPartialGrid.Construction DominatingSetPartialGrid.Correctness
open DominatingSetPartialGrid.PadDense DominatingSetPartialGrid.EmitGrid

-- The square lattice is planar: draw its vertices at the points with integer coordinates.
private theorem isPlanar_lattice : (hasse ℤ □ hasse ℤ).IsPlanar := by
  let f : ℤ × ℤ → ℝ × ℝ := Prod.map (↑) (↑)
  have hf : Function.Injective f := Int.cast_injective.prodMap Int.cast_injective
  have between {a b : ℤ} {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ 1) :
      min a b ≤ ⌊(a + t * (b - a) : ℝ)⌋ ∧ ⌈(a + t * (b - a) : ℝ)⌉ ≤ max a b := by
    rw [Int.le_floor, Int.ceil_le, Int.cast_min, Int.cast_max, min_le_iff, le_max_iff]
    rcases le_total (a : ℝ) b with h | h
    · exact ⟨Or.inl (by nlinarith), Or.inr (by nlinarith)⟩
    · exact ⟨Or.inr (by nlinarith), Or.inl (by nlinarith)⟩
  -- Rounding both coordinates of a point of an edge down, or both up, gives an end of the edge.
  have ends {v w : ℤ × ℤ} (h : (hasse ℤ □ hasse ℤ).Adj v w) {z : ℝ × ℝ}
      (hz : z ∈ Segment (f v) (f w)) :
      (⌊z.1⌋, ⌊z.2⌋) ∈ ({v, w} : Set (ℤ × ℤ)) ∧ (⌈z.1⌉, ⌈z.2⌉) ∈ ({v, w} : Set (ℤ × ℤ)) := by
    obtain ⟨t, h₀, h₁, hx, hy⟩ := hz
    have hx' := hx ▸ between (a := v.1) (b := w.1) h₀ h₁
    have hy' := hy ▸ between (a := v.2) (b := w.2) h₀ h₁
    have := Int.floor_le_ceil z.1
    have := Int.floor_le_ceil z.2
    simp only [boxProd_adj, hasse_adj, Order.covBy_iff_add_one_eq] at h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.ext_iff]
    omega
  refine Or.inr ⟨f, hf, fun v w h => hf.ne h.ne, fun v w x y hvw hxy hne z ⟨hz, hz'⟩ => ?_⟩
  obtain ⟨h₁, h₂⟩ := ends hvw hz
  obtain ⟨h₃, h₄⟩ := ends hxy hz'
  -- If the two roundings differ, they are the ends of both edges, but the edges are different.
  have hround : (⌊z.1⌋, ⌊z.2⌋) = (⌈z.1⌉, ⌈z.2⌉) := by
    by_contra hc
    exact hne (by grind)
  have hfz : f (⌊z.1⌋, ⌊z.2⌋) = z := by
    rw [Prod.mk.injEq] at hround
    exact Prod.ext ((Int.floor_le _).antisymm (hround.1 ▸ Int.le_ceil _))
      ((Int.floor_le _).antisymm (hround.2 ▸ Int.le_ceil _))
  rw [← Set.image_pair f, ← Set.image_pair f]
  exact ⟨⟨_, h₁, hfz⟩, _, h₃, hfz⟩

private theorem wellFormed_of_partialGrid {i : DominatingSetInstance}
    (h : DominatingSetPartialGrid.WellFormed i) : WellFormed i := by
  obtain ⟨hi, hK, hKn, ⟨f⟩⟩ := h
  have hG : (Graph i).IsPlanar :=
    MetaMathlibExt.FiveColor.planar_of_injective_hom isPlanar_lattice f.toHom f.injective
  exact ⟨hi, fun ⟨_, _, p, hab, _, hp⟩ => hG.not_subdivision_K33 hab p hp, hK, hKn⟩

-- The partial-grid reduction maps every bit string to a well-formed instance, which is feasible
-- exactly when the dense CNF formula of the string is satisfiable.
private theorem exists_partialGrid (w : List Bool) : ∃ i, emitGrid (padDense w) = bitEncode i ∧
    DominatingSetPartialGrid.WellFormed i ∧ (DominatingSetFeasible i ↔ DenseSAT.SAT w) := by
  cases h : (DenseSAT.decodeCNF w).isEmpty
  · obtain ⟨hm, hn⟩ := decodeCNF_nonempty_length h
    exact ⟨_, by simp [emitGrid, padDense, h, parseHeader_padded hn hm],
      gridInstance_wellFormed hm hn _,
      gridInstance_feasible_iff hm hn (decodeCNF_clause_length_le w)⟩
  · exact ⟨_, by simp [emitGrid, padDense, h, parseHeader_nil], trivialYes_wellFormed,
      iff_of_true trivialYes_feasible ⟨[], by simp [DenseSAT.cnfSat, List.isEmpty_iff.1 h]⟩⟩

/-- **SAT reduces to DOMINATING SET for K₃,₃-free graphs.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT2], comment; Johnson (1985),
Table 1; de Figueiredo, de Melo, Sasaki and Silva (2022), Table 1. -/
public theorem satDec_polyManyOneRed_dominatingSetK33Free :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec dominatingSetK33FreeDec := by
  refine (CookLevin.Hardness.denseSatDec_npHard _ SatVerifier.Machine.satDec_mem_NP).trans
    ⟨fun w => emitGrid (padDense w), isPolyTime_padDense.comp isPolyTime_emitGrid, fun w => ?_⟩
  obtain ⟨i, hi, hwf, hsat⟩ := exists_partialGrid w
  simp [DenseSAT.denseSatDec, dominatingSetK33FreeDec, hi, bitDecode_bitEncode,
    wellFormed_of_partialGrid hwf, hsat]

end MetaMathlibExt.Complexity.NPComplete.DominatingSetK33Free

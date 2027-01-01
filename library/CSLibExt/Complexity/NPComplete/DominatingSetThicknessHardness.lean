/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DominatingSetThicknessDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DominatingSetPartialGridDefs
import CSLibExt.Complexity.NPComplete.DominatingSetPartialGrid.Construction
import CSLibExt.Complexity.NPComplete.DominatingSetPartialGrid.Correctness
import CSLibExt.Complexity.NPComplete.DominatingSetPartialGrid.PadDense
import CSLibExt.Complexity.NPComplete.DominatingSetPartialGrid.EmitGrid
import CSLibExt.Computability.Complexity.CookLevin.Hardness
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Computability.Complexity.DenseSATInNP
import CSLibExt.Computability.Complexity.Basic
import MathlibExt.Combinatorics.Graph.FiveColorDrawing
import Mathlib.Order.SuccPred.Int
import Mathlib.Tactic.Linarith

/-!
# DOMINATING SET on graphs of thickness at most `k` is NP-hard

This module proves `satDec_polyManyOneRed_dominatingSetThickness`: for every fixed `k ≥ 1`, SAT
reduces in polynomial time to DOMINATING SET on graphs of thickness at most `k`.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetThickness

open MetaMathlibExt.Complexity.NPComplete.DominatingSet
open MetaMathlibExt.Complexity.NPComplete.DominatingSetPartialGrid.Construction
  (gridInstance paddedBits trivialYesInstance trivialYes_wellFormed trivialYes_feasible
    gridInstance_wellFormed)
open MetaMathlibExt.Complexity.NPComplete.DominatingSetPartialGrid.Correctness
  (gridInstance_feasible_iff)
open MetaMathlibExt.Complexity.NPComplete.DominatingSetPartialGrid.PadDense
  (padDense isPolyTime_padDense decodeCNF_clause_length_le decodeCNF_nonempty_length)
open MetaMathlibExt.Complexity.NPComplete.DominatingSetPartialGrid.EmitGrid
  (emitGrid isPolyTime_emitGrid parseHeader_padded)
open MetaMathlibExt.BitstringEncoding Cslib.Complexity

/-! ### Drawings on the integer grid -/

/- The point of the plane with the integer coordinates of `p`. -/
private def latticePoint (p : ℤ × ℤ) : ℝ × ℝ := ((p.1 : ℝ), (p.2 : ℝ))

private theorem latticePoint_injective : Function.Injective latticePoint := by
  intro p q h
  simp only [latticePoint, Prod.mk.injEq, Int.cast_inj] at h
  exact Prod.ext h.1 h.2

/- The unit step from a lattice point: to the right for `false`, upwards for `true`. -/
private def unitStep (b : Bool) : ℤ × ℤ := if b then (0, 1) else (1, 0)

/- The closed unit segment from the lattice point `L` in the direction of `unitStep b`, described by
coordinates. -/
private def OnUnit (L : ℤ × ℤ) (b : Bool) (z : ℝ × ℝ) : Prop :=
  if b then z.1 = L.1 ∧ (L.2 : ℝ) ≤ z.2 ∧ z.2 ≤ L.2 + 1
  else z.2 = L.2 ∧ (L.1 : ℝ) ≤ z.1 ∧ z.1 ≤ L.1 + 1

/- Two adjacent vertices of the grid are a lattice point `L` and `L + unitStep b`, in some order. -/
private theorem grid_adj_unit {p q : ℤ × ℤ}
    (h : (SimpleGraph.hasse ℤ □ SimpleGraph.hasse ℤ).Adj p q) :
    ∃ L b, (p = L ∧ q = L + unitStep b) ∨ (q = L ∧ p = L + unitStep b) := by
  rw [SimpleGraph.boxProd_adj, SimpleGraph.hasse_adj, SimpleGraph.hasse_adj] at h
  rcases h with ⟨h | h, h₂⟩ | ⟨h | h, h₁⟩
  · refine ⟨p, false, Or.inl ⟨rfl, ?_⟩⟩
    have := Order.covBy_iff_add_one_eq.mp h
    ext <;> simp [unitStep] <;> omega
  · refine ⟨q, false, Or.inr ⟨rfl, ?_⟩⟩
    have := Order.covBy_iff_add_one_eq.mp h
    ext <;> simp [unitStep] <;> omega
  · refine ⟨p, true, Or.inl ⟨rfl, ?_⟩⟩
    have := Order.covBy_iff_add_one_eq.mp h
    ext <;> simp [unitStep] <;> omega
  · refine ⟨q, true, Or.inr ⟨rfl, ?_⟩⟩
    have := Order.covBy_iff_add_one_eq.mp h
    ext <;> simp [unitStep] <;> omega

/- Every point of the segment between `L` and `L + unitStep b`, in either order, is on the unit
segment `OnUnit L b`. -/
private theorem onUnit_of_mem_segment {L : ℤ × ℤ} {b : Bool} {p q : ℤ × ℤ}
    (hpq : (p = L ∧ q = L + unitStep b) ∨ (q = L ∧ p = L + unitStep b)) {z : ℝ × ℝ}
    (hz : z ∈ SimpleGraph.Segment (latticePoint p) (latticePoint q)) : OnUnit L b z := by
  obtain ⟨t, ht0, ht1, hz1, hz2⟩ := hz
  rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases b <;>
    simp only [OnUnit, unitStep, latticePoint, Prod.fst_add, Prod.snd_add, Int.cast_add,
      Int.cast_one, Int.cast_zero, Bool.false_eq_true, ↓reduceIte] at hz1 hz2 ⊢ <;>
    refine ⟨by linarith, by nlinarith, by nlinarith⟩

/- The two endpoints `L` and `L + unitStep b` of a unit segment, described by coordinates. -/
private def IsEnd (L : ℤ × ℤ) (b : Bool) (e : ℤ × ℤ) : Prop :=
  if b then e.1 = L.1 ∧ (e.2 = L.2 ∨ e.2 = L.2 + 1)
  else e.2 = L.2 ∧ (e.1 = L.1 ∨ e.1 = L.1 + 1)

private theorem isEnd_iff {L : ℤ × ℤ} {b : Bool} {e : ℤ × ℤ} :
    IsEnd L b e ↔ e = L ∨ e = L + unitStep b := by
  obtain ⟨e1, e2⟩ := e
  obtain ⟨l1, l2⟩ := L
  cases b <;> simp only [IsEnd, unitStep, Bool.false_eq_true, ↓reduceIte, Prod.mk_add_mk,
    Prod.mk.injEq, add_zero] <;> constructor <;> intro h <;> omega

/- An integer between `l` and `l + 1` is one of them. -/
private theorem int_mem_unit {l c : ℤ} (h1 : (l : ℝ) ≤ c) (h2 : (c : ℝ) ≤ l + 1) :
    c = l ∨ c = l + 1 := by
  have h1' : l ≤ c := by exact_mod_cast h1
  have h2' : c ≤ l + 1 := by exact_mod_cast h2
  omega

/- Two unit intervals with different integer left ends share at most one point, an integer end of
both. -/
private theorem unit_intervals_meet {l m : ℤ} {x : ℝ} (hlm : l ≠ m) (h1 : (l : ℝ) ≤ x)
    (h2 : x ≤ l + 1) (h3 : (m : ℝ) ≤ x) (h4 : x ≤ m + 1) :
    ∃ c : ℤ, x = c ∧ (c = l ∨ c = l + 1) ∧ (c = m ∨ c = m + 1) := by
  rcases lt_or_gt_of_ne hlm with hlt | hlt
  · have hle : (l : ℝ) + 1 ≤ m := by exact_mod_cast (show l + 1 ≤ m by omega)
    refine ⟨m, by linarith, Or.inr ?_, Or.inl rfl⟩
    exact_mod_cast (show (m : ℝ) = l + 1 by linarith)
  · have hle : (m : ℝ) + 1 ≤ l := by exact_mod_cast (show m + 1 ≤ l by omega)
    refine ⟨l, by linarith, Or.inl rfl, Or.inr ?_⟩
    exact_mod_cast (show (l : ℝ) = m + 1 by linarith)

/- Two different unit segments of the grid meet at most in a lattice point that is an endpoint of
both. -/
private theorem onUnit_meet {L L' : ℤ × ℤ} {b b' : Bool} (hne : (L, b) ≠ (L', b'))
    {z : ℝ × ℝ} (h : OnUnit L b z) (h' : OnUnit L' b' z) :
    ∃ e : ℤ × ℤ, z = latticePoint e ∧ IsEnd L b e ∧ IsEnd L' b' e := by
  obtain ⟨z1, z2⟩ := z
  obtain ⟨l1, l2⟩ := L
  obtain ⟨m1, m2⟩ := L'
  cases b <;> cases b' <;> simp only [OnUnit, Bool.false_eq_true, ↓reduceIte] at h h' <;>
    obtain ⟨ha, hb, hc⟩ := h <;> obtain ⟨ha', hb', hc'⟩ := h'
  · -- both segments horizontal
    have hrow : l2 = m2 := by exact_mod_cast ha.symm.trans ha'
    have hcol : l1 ≠ m1 := fun h => hne (by rw [h, hrow])
    obtain ⟨c, hx, hcl, hcm⟩ := unit_intervals_meet hcol hb hc hb' hc'
    exact ⟨(c, l2), Prod.ext hx ha, show l2 = l2 ∧ _ from ⟨rfl, hcl⟩,
      show l2 = m2 ∧ _ from ⟨hrow, hcm⟩⟩
  · -- horizontal, then vertical
    rw [ha'] at hb hc
    rw [ha] at hb' hc'
    exact ⟨(m1, l2), Prod.ext ha' ha, show l2 = l2 ∧ _ from ⟨rfl, int_mem_unit hb hc⟩,
      show m1 = m1 ∧ _ from ⟨rfl, int_mem_unit hb' hc'⟩⟩
  · -- vertical, then horizontal
    rw [ha] at hb' hc'
    rw [ha'] at hb hc
    exact ⟨(l1, m2), Prod.ext ha ha', show l1 = l1 ∧ _ from ⟨rfl, int_mem_unit hb hc⟩,
      show m2 = m2 ∧ _ from ⟨rfl, int_mem_unit hb' hc'⟩⟩
  · -- both segments vertical
    have hcol : l1 = m1 := by exact_mod_cast ha.symm.trans ha'
    have hrow : l2 ≠ m2 := fun h => hne (by rw [hcol, h])
    obtain ⟨c, hy, hcl, hcm⟩ := unit_intervals_meet hrow hb hc hb' hc'
    exact ⟨(l1, c), Prod.ext ha hy, show l1 = l1 ∧ _ from ⟨rfl, hcl⟩,
      show l1 = m1 ∧ _ from ⟨hcol, hcm⟩⟩

/- The infinite grid is straight-line planar: each vertex is drawn at its lattice point. -/
private theorem isPlanar_grid : (SimpleGraph.hasse ℤ □ SimpleGraph.hasse ℤ).IsPlanar := by
  refine Or.inr ⟨latticePoint, latticePoint_injective,
    fun _ _ h heq => h.ne (latticePoint_injective heq), ?_⟩
  intro p q r s hpq hrs hne z hz
  obtain ⟨L, b, hL⟩ := grid_adj_unit hpq
  obtain ⟨L', b', hL'⟩ := grid_adj_unit hrs
  have hpair : (L, b) ≠ (L', b') := by
    intro hLL
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hLL
    apply hne
    rcases hL with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hL' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact Set.pair_comm _ _
    · exact Set.pair_comm _ _
    · rfl
  obtain ⟨e, rfl, he, he'⟩ :=
    onUnit_meet hpair (onUnit_of_mem_segment hL hz.1) (onUnit_of_mem_segment hL' hz.2)
  rw [isEnd_iff] at he he'
  refine ⟨?_, ?_⟩
  · rcases hL with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases he with rfl | rfl <;> simp
  · rcases hL' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases he' with rfl | rfl <;> simp

/-! ### Partial grid instances have thickness at most `k` -/

private theorem edgeGraph_le_of_subset {n : ℕ} {es es' : List (ℕ × ℕ)} (h : ∀ e ∈ es, e ∈ es') :
    Cslib.Complexity.Karp.edgeGraph n es ≤ Cslib.Complexity.Karp.edgeGraph n es' := by
  intro a b hab
  simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at hab ⊢
  exact ⟨hab.1, hab.2.imp (h _) (h _)⟩

private theorem mem_of_mem_edgeClass {i : GraphThickness.GraphThicknessInstance}
    {f : Fin i.2.1.length → Fin i.2.2} {c : Fin i.2.2} {e : ℕ × ℕ}
    (h : e ∈ GraphThickness.edgeClass i f c) : e ∈ i.2.1 := by
  simp only [GraphThickness.edgeClass, List.mem_map, List.mem_filter] at h
  obtain ⟨j, -, rfl⟩ := h
  exact List.get_mem _ _

/- A well-formed partial grid instance is a well-formed instance for every thickness bound
`k ≥ 1`: all its edges go to one class, whose graph is drawn on the grid. -/
private theorem wellFormed_of_partialGrid {k : ℕ} (hk : 1 ≤ k) {i : DominatingSetInstance}
    (h : DominatingSetPartialGrid.WellFormed i) : WellFormed k i := by
  obtain ⟨hwf, hK, hKn, ⟨φ⟩⟩ := h
  have hplanar : (Graph i).IsPlanar :=
    FiveColor.planar_of_injective_hom isPlanar_grid φ.toHom φ.injective
  refine ⟨hwf, ⟨fun _ => ⟨0, hk⟩, fun c => ?_⟩, hK, hKn⟩
  exact FiveColor.planar_of_injective_hom hplanar
    (SimpleGraph.Hom.ofLE (edgeGraph_le_of_subset fun _ he =>
      mem_of_mem_edgeClass (i := withThickness k i) he))
    fun _ _ h => h

/-! ### The reduction from dense CNF-SAT -/

/- The map from dense CNF-SAT: the partial grid construction `emitGrid`, after `padDense`. -/
private def gridOf (w : List Bool) : List Bool := emitGrid (padDense w)

/- The map lands on the fixed yes-instance for a formula without clauses, and otherwise on the grid
instance of the formula. -/
private theorem gridOf_eq (w : List Bool) :
    (DenseSAT.decodeCNF w = [] ∧ gridOf w = bitEncode trivialYesInstance) ∨
      (0 < (DenseSAT.decodeCNF w).length ∧ 0 < w.length / 2 ∧
        gridOf w = bitEncode (gridInstance (DenseSAT.decodeCNF w).length (w.length / 2)
          (paddedBits (w.length / 2) (DenseSAT.decodeCNF w)))) := by
  rcases eq_or_ne (DenseSAT.decodeCNF w) [] with hφ | hφ
  · refine Or.inl ⟨hφ, ?_⟩
    have hpad : padDense w = [] := by simp [padDense, hφ]
    rw [gridOf, hpad]
    rfl
  · obtain ⟨hm, hn⟩ := decodeCNF_nonempty_length (w := w) (by simp [hφ])
    refine Or.inr ⟨hm, hn, ?_⟩
    have hpad : padDense w = List.replicate (w.length / 2) true ++ false ::
        (List.replicate (DenseSAT.decodeCNF w).length true ++ false ::
          paddedBits (w.length / 2) (DenseSAT.decodeCNF w)) := by
      simp [padDense, hφ]
    rw [gridOf, hpad, emitGrid, parseHeader_padded hn hm]

private theorem gridOf_correct {k : ℕ} (hk : 1 ≤ k) (w : List Bool) :
    DenseSAT.denseSatDec w = dominatingSetThicknessDec k (gridOf w) := by
  classical
  unfold DenseSAT.denseSatDec dominatingSetThicknessDec
  rcases gridOf_eq w with ⟨hφ, he⟩ | ⟨hm, hn, he⟩
  · rw [he, bitDecode_bitEncode]
    simp only [decide_eq_decide]
    refine ⟨fun _ => ⟨wellFormed_of_partialGrid hk trivialYes_wellFormed, trivialYes_feasible⟩,
      fun _ => ⟨[], ?_⟩⟩
    intro c hc
    simp [hφ] at hc
  · rw [he, bitDecode_bitEncode]
    simp only [decide_eq_decide]
    have hfeas := gridInstance_feasible_iff hm hn (decodeCNF_clause_length_le w)
    exact ⟨fun hsat => ⟨wellFormed_of_partialGrid hk (gridInstance_wellFormed hm hn _),
      hfeas.mpr hsat⟩, fun h => hfeas.mp h.2⟩

/-- **SAT reduces to DOMINATING SET on graphs of thickness at most `k` for every fixed `k ≥ 1`.**
The reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT2], comment; Johnson (1984),
Section 3; Johnson (1985), Table 1. -/
public theorem satDec_polyManyOneRed_dominatingSetThickness (k : ℕ) (_hk : 1 ≤ k) :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec (dominatingSetThicknessDec k) :=
  -- From SAT to dense CNF-SAT, then the partial grid construction `gridOf`.
  (CookLevin.Hardness.denseSatDec_npHard _ SatVerifier.Machine.satDec_mem_NP).trans
    ⟨gridOf, isPolyTime_padDense.comp isPolyTime_emitGrid, gridOf_correct _hk⟩

end MetaMathlibExt.Complexity.NPComplete.DominatingSetThickness

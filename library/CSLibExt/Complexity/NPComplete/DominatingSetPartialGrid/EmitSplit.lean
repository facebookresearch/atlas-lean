/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DominatingSetPartialGrid.PortDrawing
public import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Complexity.NPComplete.DominatingSetPartialGrid.Correctness
import CSLibExt.Complexity.NPComplete.DominatingSetPartialGrid.EmitGrid
import CSLibExt.Complexity.NPComplete.DominatingSetPartialGrid.PadDense
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Composition

/-!
# Emitting the split grid in polynomial time

The input word travels alongside the ordinary grid instance. Its length determines the
width and bounds the number of paths, even though the vertex count has binary encoding.
The machine only needs the sum of the coordinates, not the drawing itself.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetPartialGrid.PortSplit

open MetaMathlibExt BitstringEncoding ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.DominatingSet
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)
open Cslib.Complexity.DenseSAT Cslib.Complexity.PolynomialEncoding
open Construction Gadgets Correctness EmitGrid PadDense

private theorem polyTable {α : Type} [BitstringEncoding α] {g : α → ℕ}
    (hg : PolyRaw g) (f : ℕ → ℕ) (k : ℕ) (hk : ∀ a, g a < k) :
    PolyRaw (fun a => f (g a)) := by
  have table (m : ℕ) : PolyRaw (fun a => if g a < m then f (g a) else 0) := by
    induction m with
    | zero => simpa using (PolyRaw.const (α := α) (0 : ℕ))
    | succ m ih =>
      refine (PolyRaw.ite ((hg.pair (.const m)).comp .natEq) (.const (f m)) ih).congr fun a => ?_
      simp only [decide_eq_true_eq]
      split_ifs <;> congr 1 <;> omega
  exact (table k).congr fun a => ite_eq_left (hk a)

private theorem polyHeight : PolyRaw (fun p : ℕ × ℕ => height p.1 p.2) := by
  let offset (c : ℕ → ℤ × ℤ) (r : ℕ) := ((c r).1 + (c r).2 + 6).toNat
  have hn : PolyRaw (fun p : ℕ × ℕ => p.1) := .fst
  have hv : PolyRaw (fun p : ℕ × ℕ => p.2) := .snd
  have modRaw : PolyRaw (fun p : ℕ × ℕ => p.1 % p.2) := BinaryNatArith.natMod_raw
  have b := hn.natMul (.const varV)
  have t := (hv.natSub b).natDiv (.const tileV)
  have cols := (PolyRaw.const 2).natMul hn
  have vo := polyTable ((hv.pair (.const varV)).comp modRaw) (offset varCoord) varV
    (fun _ => Nat.mod_lt _ (show 0 < varV by decide))
  have toff := polyTable (((hv.natSub b).pair (.const tileV)).comp modRaw)
    (offset tileCoord) tileV (fun _ => Nat.mod_lt _ (show 0 < tileV by decide))
  have var := ((PolyRaw.const (2 * tileW)).natMul (hv.natDiv (.const varV))).natAdd vo
  have tile := (((PolyRaw.const tileW).natMul ((t.pair cols).comp modRaw)).natAdd
    ((PolyRaw.const tileH).natMul (t.natDiv cols))).natAdd toff
  refine (PolyRaw.ite ((hv.pair b).comp .natLt) var tile).congr fun p => ?_
  apply (Nat.cast_injective (R := ℤ))
  rw [height_cast]
  simp only [decide_eq_true_eq, gridCoord, offset]
  split
  · have hb := varCoord_bounds ⟨p.2 % varV, Nat.mod_lt _ (by decide)⟩
    dsimp only [tileW] at hb ⊢
    push_cast
    omega
  · have hb := tileCoord_bounds ⟨(p.2 - p.1 * varV) % tileV, Nat.mod_lt _ (by decide)⟩
    dsimp only [tileW, tileH] at hb ⊢
    push_cast
    omega

private theorem polyPath : PolyRaw path := by
  have a : PolyRaw (fun v : ℕ => 4 * v) := (PolyRaw.const 4).natMul .id
  have b := a.natAdd (.const 1)
  have c := a.natAdd (.const 2)
  exact (a.pair b).cons ((b.pair c).cons ((c.pair (a.natAdd (.const 3))).singleton))

private theorem polyWire : PolyRaw (fun p : ℕ × ℕ × ℕ => wire (height p.1) p.2) := by
  have a : PolyRaw (fun p : ℕ × ℕ × ℕ => p.2.1) := .snd_fst
  have b : PolyRaw (fun p : ℕ × ℕ × ℕ => p.2.2) := .snd_snd
  have x := (PolyRaw.const 4).natMul a
  have y := (PolyRaw.const 4).natMul b
  have ha := (PolyRaw.fst.pair a).comp polyHeight
  have hb := (PolyRaw.fst.pair b).comp polyHeight
  refine (PolyRaw.ite ((ha.pair hb).comp .natLt) ((x.natAdd (.const 3)).pair y)
    (x.pair (y.natAdd (.const 3)))).congr fun p => ?_
  simp only [wire, decide_eq_true_eq]

private abbrev Input := List Bool × DominatingSetInstance

private def limit (l : ℕ) := 2 + totalVerts l l

private def bounded (p : Input) : DominatingSetInstance :=
  (if p.2.1 < limit p.1.length then p.2.1 else 0, p.2.2)

open Polynomial in
private noncomputable def limitPoly : Polynomial ℕ := C 2 + (X * C varV + X * (C 2 * X) * C tileV)

private theorem range_bound (p : Input) {l : ℕ} (hl : p.1.length ≤ l) :
    (bounded p).1 ≤ limitPoly.eval l := by
  refine le_trans ?_ (TM2Composition.eval_mono _ hl)
  simp only [limitPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]
  change (bounded p).1 ≤ limit p.1.length
  simp only [bounded]
  split_ifs <;> omega

private theorem polyBoundedSplit : PolyRaw (fun p : Input =>
    split (bounded p) (height (p.1.length / 2))) := by
  have hl : PolyRaw (fun p : Input => p.1.length) := PolyRaw.fst.comp .length
  have size : PolyRaw (fun p : Input => p.2.1) := .snd_fst
  have cap : PolyRaw (fun p : Input => limit p.1.length) :=
    (PolyRaw.const 2).natAdd ((hl.natMul (.const varV)).natAdd
      ((hl.natMul ((PolyRaw.const 2).natMul hl)).natMul (.const tileV)))
  have hv : PolyRaw (fun p : Input => (bounded p).1) := by
    refine (PolyRaw.ite ((size.pair cap).comp .natLt) size (.const 0)).congr fun p => ?_
    simp only [bounded, decide_eq_true_eq]
  have hr := hv.range limitPoly fun p => range_bound p (by
    rw [PolyRaw.encode_prod, List.length_append, length_delimit]
    have := PolyRaw.length_le_encode_list p.1
    omega)
  have he : PolyRaw (fun p : Input => p.2.2.1) := PolyRaw.snd_snd.comp .fst
  have hk : PolyRaw (fun p : Input => p.2.2.2) := PolyRaw.snd_snd.comp .snd
  have paths := PolyRaw.listFlatMap (f := fun _ => path) hr (PolyRaw.snd.comp polyPath)
  have width := hl.natDiv (.const 2)
  have wpoly := (((PolyRaw.fst (β := ℕ × ℕ)).comp width).pair PolyRaw.snd).comp polyWire
  dsimp only at wpoly
  have wires := PolyRaw.listMap (f := fun p : Input => wire (height (p.1.length / 2))) he wpoly
  simp only [split, bounded] at hv paths ⊢
  exact ((PolyRaw.const 4).natMul hv).pair ((paths.append wires).pair (hv.natAdd hk))

def source (w : List Bool) : DominatingSetInstance :=
  if (decodeCNF w).isEmpty then trivialYesInstance
  else gridInstance (decodeCNF w).length (w.length / 2) (paddedBits (w.length / 2) (decodeCNF w))

def output (w : List Bool) : DominatingSetInstance := split (source w) (height (w.length / 2))

private theorem encode_source (w : List Bool) : emitGrid (padDense w) = bitEncode (source w) := by
  by_cases h : (decodeCNF w).isEmpty = true
  · simp only [padDense, source, h, ↓reduceIte]
    rfl
  · obtain ⟨hm, hn⟩ := decodeCNF_nonempty_length (w := w) (by simpa using h)
    simp only [padDense, source, h, Bool.false_eq_true, ↓reduceIte, emitGrid,
      parseHeader_padded hn hm]

private theorem bounded_source (w : List Bool) : bounded (w, source w) = source w := by
  have count (x : List Bool) (c : Clause) : (decodeAux x c).length ≤ x.length := by
    induction x, c using decodeAux.induct <;> simp only [decodeAux, List.length_cons,
      List.length_nil] <;> omega
  have h : (source w).1 < limit w.length := by
    unfold source
    split
    · change 1 < 2 + totalVerts w.length w.length
      omega
    · have hm : (decodeCNF w).length ≤ w.length := count w []
      have hn := Nat.div_le_self w.length 2
      have hle : totalVerts (decodeCNF w).length (w.length / 2) ≤ totalVerts w.length w.length :=
        Nat.add_le_add (Nat.mul_le_mul_right _ hn)
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul hm (Nat.mul_le_mul_left _ hn)))
      exact lt_of_le_of_lt hle (by unfold limit; omega)
  simp only [bounded, h, ↓reduceIte]

/-- A polynomial-time map on bit strings sends the canonical encoding of any bit list $w$
to the canonical encoding of its partial-grid dominating set instance: the grid for the padded
dense CNF decoded from $w$, or one isolated vertex with budget $1$ if there are no clauses. -/
theorem source_poly : PolyRaw source := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  refine ⟨_, hu.comp (isPolyTime_padDense.comp isPolyTime_emitGrid), fun w => ?_⟩
  simp only [Function.comp_apply, StreamScan.unframeBits_encode, encode_source]

/-- For each fixed $k \in \mathbb{N}$, a polynomial-time map on bit strings sends the canonical
encoding of any bit list $w$ to that of the increasing list of natural numbers below $nk$,
where $n$ counts the vertices of the partial grid for the padded dense CNF decoded from $w$
(and $n = 1$ if there are no clauses). -/
theorem source_range (k : ℕ) : PolyRaw fun w => List.range ((source w).1 * k) := by
  refine PolyRaw.range ((source_poly.comp PolyRaw.fst).natMul (.const k))
    (limitPoly * Polynomial.C k) fun w => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C]
  have h := range_bound (w, source w) (PolyRaw.length_le_encode_list w)
  rw [bounded_source] at h
  exact Nat.mul_le_mul_right _ h

theorem poly_output : IsPolyTime (fun w => bitEncode (output w)) := by
  have pair : IsPolyTime (fun w => bitEncode (w, source w)) := by
    simp only [PolyRaw.encode_pair, ← encode_source]
    exact FrameLoop.polyPack polyEncode (isPolyTime_padDense.comp isPolyTime_emitGrid)
  obtain ⟨F, hF, he⟩ := polyBoundedSplit
  have eq : (fun w => bitEncode (output w)) = fun w => F (bitEncode (w, source w)) := by
    funext w
    simp only [he, bounded_source, output]
  rw [eq]
  exact pair.comp hF

private theorem portSourceStep {m n : ℕ} {bits : List Bool} {u v : ℕ}
    (hmem : (u, v) ∈ gridEdges m n bits) : isGridEdge (gridCoord n u) (gridCoord n v) :=
  gridCoord_isGridEdge hmem

theorem source_layout (w : List Bool) : Layout (source w) (w.length / 2) := by
  unfold source
  split
  · exact fun _ he => by simp [trivialYesInstance] at he
  · exact fun e he => portSourceStep (u := e.1) (v := e.2) he

/-- For any bit string $w$, let $n$, $E$ and $K$ be the vertex count, edge list and budget of
the dominating set instance constructed from the padded dense CNF decoded from $w$, using one
isolated vertex with budget $1$ if there are no clauses. The graph embeds as a subgraph of the
square grid $\mathbb{Z}^2$, $0 < K \le n$, and $E$ has no repeats and satisfies $u < v < n$
for every entry $(u,v)$. The graph has a dominating set of size at most $K$ if and only if
some finite Boolean assignment satisfies the CNF decoded from $w$. -/
theorem source_spec (w : List Bool) :
    DominatingSetPartialGrid.WellFormed (source w) ∧
    (∀ e ∈ (source w).2.1, e.1 < e.2 ∧ e.2 < (source w).1) ∧
    (DominatingSetFeasible (source w) ↔ ∃ a, cnfSat (decodeCNF w) a) := by
  by_cases h : decodeCNF w = []
  · simp only [source, h, List.isEmpty_nil, ↓reduceIte]
    exact ⟨trivialYes_wellFormed, fun _ he => by simp [trivialYesInstance] at he,
      fun _ => ⟨[], fun _ hc => by simp at hc⟩, fun _ => trivialYes_feasible⟩
  obtain ⟨hm, hn⟩ := decodeCNF_nonempty_length (w := w) (by simp [h])
  have he : (decodeCNF w).isEmpty = false := by simp [h]
  simp only [source, he, Bool.false_eq_true, ↓reduceIte]
  exact ⟨gridInstance_wellFormed hm hn _, fun _ e => gridEdges_bounds hm _ e,
    gridInstance_feasible_iff hm hn (decodeCNF_clause_length_le w)⟩

theorem output_spec (w : List Bool) :
    DominatingSet.WellFormed (output w) ∧ 0 < (output w).2.2 ∧ (output w).2.2 ≤ (output w).1 ∧
    (DominatingSetFeasible (output w) ↔ ∃ a, cnfSat (decodeCNF w) a) := by
  obtain ⟨⟨hw, hp, hk, _⟩, ho, hs⟩ := source_spec w
  exact ⟨wellFormed _ hw.1 ho, by simp only [output, split]; omega,
    by simp only [output, split]; omega, (feasible_iff (source_layout w).rising).trans hs⟩

end MetaMathlibExt.Complexity.NPComplete.DominatingSetPartialGrid.PortSplit

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DominatingSetPartialGrid.PortDrawing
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

private theorem range_bound (p : Input) : (bounded p).1 ≤
    (Polynomial.C 2 + Polynomial.X * Polynomial.C varV +
      Polynomial.X * (Polynomial.C 2 * Polynomial.X) * Polynomial.C tileV).eval
      (bitEncode p).length := by
  have hb : p.1.length ≤ (bitEncode p).length := by
    rw [PolyRaw.encode_prod, List.length_append, length_delimit]
    have := PolyRaw.length_le_encode_list p.1
    omega
  have hc : (bounded p).1 ≤ limit p.1.length := by
    simp only [bounded]
    split_ifs <;> omega
  refine le_trans ?_ (TM2Composition.eval_mono _ hb)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    add_assoc]
  exact hc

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
  have hr := hv.range _ range_bound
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

/- The containment theorem supplies an existential embedding. The emitter needs the
particular coordinates used by `height`, including at the boundaries between blocks. -/
private theorem portVarAnchor {n j r : ℕ} (hj : j < n) (hr : r < varV) :
    gridCoord n (varBase j + r) = (32 * (j : ℤ) + (varCoord r).1, (varCoord r).2) := by
  have h : varBase j + r < n * varV := by dsimp only [varBase, varV] at hr ⊢; omega
  have hd : (varBase j + r) / varV = j := by dsimp only [varBase, varV] at hr ⊢; omega
  have hm : (varBase j + r) % varV = r := by dsimp only [varBase, varV] at hr ⊢; omega
  rw [gridCoord, ite_eq_left h]
  simp only [hd, hm]
  rfl

private theorem portTileAnchor {n i c r : ℕ} (hc : c < 2 * n) (hr : r < tileV) :
    gridCoord n (tileBase n i c + r) =
      (16 * (c : ℤ) + (tileCoord r).1, 12 * (i : ℤ) + (tileCoord r).2) := by
  have h : ¬tileBase n i c + r < n * varV := by unfold tileBase; omega
  have hd : (tileBase n i c + r - n * varV) / tileV = i * (2 * n) + c := by
    dsimp only [tileBase, tileV] at hr ⊢
    omega
  have hm : (tileBase n i c + r - n * varV) % tileV = r := by
    dsimp only [tileBase, tileV] at hr ⊢
    omega
  rw [gridCoord, ite_eq_right h]
  simp only [hd, hm, Nat.mul_comm i (2 * n), Nat.mul_add_mod, Nat.mod_eq_of_lt hc,
    Nat.mul_add_div (show 0 < 2 * n by omega), Nat.div_eq_of_lt hc, Nat.add_zero]
  rfl

private theorem portSourceStep {m n : ℕ} {bits : List Bool} {u v : ℕ}
    (hmem : (u, v) ∈ gridEdges m n bits) : isGridEdge (gridCoord n u) (gridCoord n v) := by
  rcases (mem_gridEdges_iff m n bits (u, v)).mp hmem with ⟨j, hj, hv⟩ | ⟨i, hi, c, hc, ht⟩
  · simp only [varBlockEdges, List.mem_cons, List.mem_reverse, shiftEdges, List.mem_map,
      Prod.mk.injEq] at hv
    rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨e, he, rfl, rfl⟩
    · have h : n * varV + 2 * j * tileV + tileV = tileBase n 0 (2 * j + 1) := by
        simp [tileBase, Nat.add_mul, Nat.add_assoc]
      rw [h, portVarAnchor hj (by decide), portTileAnchor (by omega) (by decide),
        varCoord_ports.2, tileCoord_ports.2.2.1]
      simp only [isGridEdge, decide_eq_true_eq]
      omega
    · have h : n * varV + 2 * j * tileV = tileBase n 0 (2 * j) := by simp [tileBase]
      rw [h, portVarAnchor hj (by decide), portTileAnchor (by omega) (by decide),
        varCoord_ports.1, tileCoord_ports.2.2.1]
      simp only [isGridEdge, decide_eq_true_eq]
      omega
    · obtain ⟨h₁, h₂, hstep⟩ := varEdges_valid e he
      rw [portVarAnchor hj (h₁.trans h₂), portVarAnchor hj h₂]
      simpa [isGridEdge] using hstep
  · rcases (mem_tileBlockEdges_iff m n i c _ (u, v)).mp ht with
      ⟨e, he, eq⟩ | ⟨hr, eq⟩ | ⟨_, eq⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      obtain ⟨h₁, h₂, hstep⟩ := tileAllEdges_valid e (mem_tileAllEdges_of_config he)
      rw [portTileAnchor hc (h₁.trans h₂), portTileAnchor hc h₂]
      simpa [isGridEdge] using hstep
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      have h : tileBase n i c + tileV = tileBase n i (c + 1) := by
        simp [tileBase, ← Nat.add_assoc, Nat.add_mul]
      rw [h, portTileAnchor hc (by decide), portTileAnchor hr (by decide),
        tileCoord_ports.1, tileCoord_ports.2.1]
      simp only [isGridEdge, decide_eq_true_eq]
      omega
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      rw [portTileAnchor hc (by decide), portTileAnchor hc (by decide),
        tileCoord_ports.2.2.1, tileCoord_ports.2.2.2]
      simp only [isGridEdge, decide_eq_true_eq]
      omega

theorem source_layout (w : List Bool) : Layout (source w) (w.length / 2) := by
  unfold source
  split
  · exact fun _ he => by simp [trivialYesInstance] at he
  · exact fun e he => portSourceStep (u := e.1) (v := e.2) he

private theorem source_spec (w : List Bool) :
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

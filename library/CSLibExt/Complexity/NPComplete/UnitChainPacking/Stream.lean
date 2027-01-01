/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UnitChainPacking.Arithmetic

/-!
# Generating the coloring items in polynomial time

Apply a polynomial block map to each item as it is generated, without encoding or
decoding intermediate triples. This allows the same enumeration for weights and arcs.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UnitChainPacking

open ComplexityTheory MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open PolyCount (const)

local notation "Word" => List Bool

/-- A block depending on the graph word and one number can be emitted in polynomial
time when the word and the unary number are supplied by polynomial-time maps. -/
def BlockMap (f : Word → ℕ → Word) : Prop :=
  ∀ {x : Word → Word} {k : Word → ℕ}, IsPolyTime x → PolyCount k →
    IsPolyTime (fun s => f (x s) (k s))

private def dim (s : Word) := (4 * vertices s + 1) * (edges s).length
private def cut (s : Word) := 3 * vertices s * (edges s).length

private theorem poly_dim : PolyCount dim :=
  (((const 4).mul poly_vertices).add (const 1)).mul poly_edges_length

private theorem poly_cut : PolyCount cut :=
  ((const 3).mul poly_vertices).mul poly_edges_length

variable {f : Word → ℕ → Word}

private theorem poly_axis (hf : BlockMap f) {r d : Word → ℕ → ℕ}
    (hr : ∀ {x : Word → Word} {k : Word → ℕ}, IsPolyTime x → PolyCount k →
      PolyCount (fun w => r (x w) (k w)))
    (hd : ∀ {x : Word → Word} {k : Word → ℕ}, IsPolyTime x → PolyCount k →
      PolyCount (fun w => d (x w) (k w))) :
    IsPolyTime (fun s => ((List.range (dim s)).flatMap fun i =>
      if i < cut s then [r s i, d s i] else [r s i, d s i, d s i]).flatMap (f s)) := by
  simp only [List.flatMap_assoc]
  apply polyFlatMapRange poly_dim
  have hi := PolyCount.length polyFirstFrame
  have ha := hf polyAfterFrame (hr polyAfterFrame hi)
  have hb := hf polyAfterFrame (hd polyAfterFrame hi)
  have hc : IsPolyTime (fun s => decide ((firstFrame s).length < cut (afterFrame s))) :=
    (hi.add (const 1)).le (poly_cut.precomp polyAfterFrame)
  convert polyIte hc (polyAppend ha hb)
    (polyAppend ha (polyAppend hb hb)) using 2 with s
  simp only [decide_eq_true_eq]
  split <;> simp

private theorem axis_x (hf : BlockMap f) :
    IsPolyTime (fun s => (xItems (dim s) (cut s)).flatMap (f s)) := by
  apply poly_axis hf (r := fun s i => binVal (dim s) 1 0 0 (dim s - 1 - i) 2)
    (d := fun s i => binVal (dim s) 1 0 0 (dim s - 1 - i) 1)
  all_goals
    intro x k hx hk
    have hq := poly_dim.precomp hx
    exact poly_binVal hq (const 1) (const 0) (const 0) ((hq.sub (const 1)).sub hk) (const _)

private theorem axis_y (hf : BlockMap f) :
    IsPolyTime (fun s => (yItems (dim s) (cut s)).flatMap (f s)) := by
  apply poly_axis hf (r := fun s i => binVal (dim s) 4 0 (dim s - 1 - i) 0 2)
    (d := fun s i => binVal (dim s) 4 0 (dim s - 1 - i) 0 1)
  all_goals
    intro x k hx hk
    have hq := poly_dim.precomp hx
    exact poly_binVal hq (const 4) (const 0) ((hq.sub (const 1)).sub hk) (const 0) (const _)

private theorem axis_z (hf : BlockMap f) :
    IsPolyTime (fun s => (zItems (dim s) (cut s)).flatMap (f s)) := by
  apply poly_axis hf (r := fun s i => binVal (dim s) 16 (dim s - 1 - i) 0 0 0)
    (d := fun s i => binVal (dim s) 16 (dim s - 1 - i) 0 0 2)
  all_goals
    intro x k hx hk
    have hq := poly_dim.precomp hx
    exact poly_binVal hq (const 16) ((hq.sub (const 1)).sub hk) (const 0) (const 0) (const _)

private def output (f : Word → ℕ → Word) (s : Word) (t : ℕ × ℕ × ℕ) :=
  f s (binVal (dim s) 64 t.2.2 t.2.1 t.1 1)

private theorem emit (hf : BlockMap f) {s : Word → Word} {x y z : Word → ℕ}
    (hs : IsPolyTime s) (hx : PolyCount x) (hy : PolyCount y) (hz : PolyCount z) :
    IsPolyTime (fun w => output f (s w) (x w, y w, z w)) :=
  hf hs (poly_binVal (poly_dim.precomp hs) (const 64) hz hy hx (const 1))

private theorem emit_free (hf : BlockMap f) (c : ℕ) :
    IsPolyTime (fun s => (freeTriples (vertices s) (edges s).length c).flatMap (output f s)) := by
  simp only [freeTriples, List.flatMap_map]
  apply polyFlatMapRange poly_edges_length
  have hn := poly_vertices.precomp polyAfterFrame
  have hh := (poly_cut.precomp polyAfterFrame).add
    ((PolyCount.length polyFirstFrame).mul (hn.add (const 1)))
  exact emit hf polyAfterFrame (hh.add (const 2)) (hh.add (const c)) (hh.add hn)

private theorem emit_grid {g : Word → ℕ → ℕ → ℕ × ℕ × ℕ}
    (hg : ∀ {s : Word → Word} {v e : Word → ℕ}, IsPolyTime s → PolyCount v → PolyCount e →
      IsPolyTime (fun w => output f (s w) (g (s w) (v w) (e w)))) :
    IsPolyTime (fun s => ((List.range (vertices s)).flatMap fun v =>
      (List.range (edges s).length).map (g s v)).flatMap (output f s)) := by
  simp only [List.flatMap_assoc, List.flatMap_map]
  apply polyFlatMapRange poly_vertices
  apply polyFlatMapRange (poly_edges_length.precomp polyAfterFrame)
  exact hg (polyAfterFrame.comp polyAfterFrame)
    ((PolyCount.length polyFirstFrame).precomp polyAfterFrame) (PolyCount.length polyFirstFrame)

private theorem emit_pass (hf : BlockMap f) (c : ℕ) :
    IsPolyTime (fun s => (passTriples (vertices s) (edges s).length c).flatMap (output f s)) := by
  unfold passTriples
  apply emit_grid
  intro s v e hs hv he
  have hn := poly_vertices.precomp hs
  have hl := ((const 3).mul ((he.mul hn).add hv)).add (const c)
  have hh := (poly_cut.precomp hs).add (he.mul (hn.add (const 1)))
  exact emit hf hs hl hl (hh.add hv)

private theorem emit_absorb (hf : BlockMap f) (c : ℕ) :
    IsPolyTime (fun s => (absorbTriples (vertices s) (edges s).length c).flatMap (output f s)) := by
  have heq (n m : ℕ) : absorbTriples n m c =
      (List.range n).flatMap fun v => (List.range m).map fun e =>
        (3 * (e * n + v) + c, 3 * ((if e + 1 = m then 0 else e + 1) * n + v) + c,
          3 * (e * n + v) + c) := by
    unfold absorbTriples
    congr 1
    funext v
    apply List.map_congr_left
    intro e he
    have h := List.mem_range.mp he
    split
    · rename_i h'
      rw [h', Nat.mod_self]
    · rw [Nat.mod_eq_of_lt (show e + 1 < m by omega)]
  simp only [heq]
  apply emit_grid
  intro s v e hs hv he
  have hn := poly_vertices.precomp hs
  have hl := ((const 3).mul ((he.mul hn).add hv)).add (const c)
  have he' := he.add (const 1)
  have hm := poly_edges_length.precomp hs
  have hr := PolyCount.branch (he'.eq hm) (const 0) he'
  exact emit hf hs hl (((const 3).mul ((hr.mul hn).add hv)).add (const c)) hl

private theorem poly_rank {u v w : Word → ℕ} (hu : PolyCount u) (hv : PolyCount v)
    (hw : PolyCount w) : PolyCount (fun s => dummyRank (u s) (v s) (w s)) :=
  (hw.sub (PolyCount.branch (p := fun s => u s < w s)
    ((hu.add (const 1)).le hw) (const 1) (const 0))).sub
    (PolyCount.branch (p := fun s => v s < w s)
      ((hv.add (const 1)).le hw) (const 1) (const 0))

private theorem emit_port (hf : BlockMap f) (c : ℕ) :
    IsPolyTime (fun s => (portTriples (vertices s) (edges s) c).flatMap (output f s)) := by
  unfold portTriples
  apply emit_grid
  intro s v e hs hv he
  have hn := poly_vertices.precomp hs
  have hl := ((const 3).mul ((he.mul hn).add hv)).add (const c)
  have hh := (poly_cut.precomp hs).add (he.mul (hn.add (const 1)))
  obtain ⟨hu, hw⟩ := poly_endpoints hs he
  have hd := (hh.add (const 3)).add (poly_rank hu hw hv)
  have h₁ := emit hf hs hh (hh.add (const c)) hl
  have h₂ := emit hf hs (hh.add (const 1)) (hh.add (const c)) hl
  have h₃ := emit hf hs hd hd hl
  convert polyIte (hv.eq hu) h₁ (polyIte (hv.eq hw) h₂ h₃) using 2 with t
  simp only [cut, decide_eq_true_eq]
  split_ifs <;> rfl

/-- Applying any polynomial block map to the coloring items generated from the
vertex and edge runs of a word takes polynomial time on all input words. -/
theorem poly_colorItems (hf : BlockMap f) :
    IsPolyTime (fun s => (colorItems (vertices s) (edges s)).flatMap (f s)) := by
  have ht : IsPolyTime (fun s =>
      (colorTriples (vertices s) (edges s)).flatMap (output f s)) := by
    simp only [colorTriples, List.flatMap_append]
    exact polyAppend (polyAppend (polyAppend
      (polyAppend (polyAppend (emit_free hf 0) (emit_free hf 1)) (emit_free hf 2))
      (polyAppend (polyAppend (emit_pass hf 0) (emit_pass hf 1)) (emit_pass hf 2)))
      (polyAppend (polyAppend (emit_absorb hf 0) (emit_absorb hf 1)) (emit_absorb hf 2)))
      (polyAppend (polyAppend (emit_port hf 0) (emit_port hf 1)) (emit_port hf 2))
  simp only [colorItems, fourBinItems, tItems, List.flatMap_append, List.flatMap_map]
  exact polyAppend (polyAppend (polyAppend (axis_x hf) (axis_y hf)) (axis_z hf)) ht

end MetaMathlibExt.Complexity.NPComplete.UnitChainPacking

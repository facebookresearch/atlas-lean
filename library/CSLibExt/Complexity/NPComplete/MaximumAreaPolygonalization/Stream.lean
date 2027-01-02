/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Border
public import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Interface5

/-!
# The finite table and its site enumeration

Choose local wire descriptions and fix one order for the rows of
each of the finitely many cell modes. Translating and concatenating
these lists gives the path vertices with the external terminal omitted.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.Streets

open Lanes Wires Switch

/-- Local wire data in coordinates of the cell origin. -/
def localData : (a : Mode) → Token a → Kind → Tape := Classical.choose local_words

/-- All entries for the cell, translated vertically to put the
northwest attachment at height zero. -/
def block (a : Mode) : Multiset Site :=
  ∑ t : Token a, ∑ q : Kind,
    (↑(rows (breakAt a t q) ((localData a t q).move (0, 1702500))) : Multiset Site)

/-- A fixed table of cell size, the attachment and all interior sites. -/
def table : Table := ⟨2480000, 2280000, (10000, 0), fun a => (block a).toList⟩

/-- Horizontal coordinate of the center of the first column. -/
def baseX (m k : ℕ) : ℤ := 4 * (extent table m k : ℤ)

variable {m k : ℕ}

/-- The translation of the whole array in square coordinates agrees
with the translation used by the bitstring map. -/
theorem origin_eq (u : Positions.Box m k) :
    (baseX m k, 1702500) + vector (offset u) =
      shift table m k u.1 u.2 + (0, 1702500) := by
  simp only [offset, baseX, shift, vector, Prod.ext_iff, Prod.fst_add, Prod.snd_add,
    show table.width = 2480000 from rfl, show table.height = 2280000 from rfl]
  omega

private theorem tape_add (t : Tape) (z w : Z) : (t.move w).move z = t.move (z + w) := by
  simp [Tape.move, Function.comp_def, add_assoc]

/-- The chosen data at a cell translate to the actual path endpoints,
interior, and adjacent polygon corners. -/
theorem tape_eq (b : List Bool) (u : Positions.Box m k) (t : Token (flags b u)) (q : Kind) :
    (paths m k b (baseX m k, 1702500)).tape (Medial.advance (diagram m k b)) (q, lineAt b u t) =
      ((localData (flags b u) t q).move (0, 1702500)).move (shift table m k u.1 u.2) := by
  have h := Classical.choose_spec local_words m k b u t q (baseX m k, 1702500)
  rw [tape_add, ← origin_eq]
  exact Prod.ext h.1 (Prod.ext h.2.1 (Prod.ext h.2.2.1 (Prod.ext h.2.2.2.1
    (Prod.ext h.2.2.2.2.1 (Prod.ext h.2.2.2.2.2.1 h.2.2.2.2.2.2)))))

private theorem range_flat (n : ℕ) (f : ℕ → List Site) :
    (↑((List.range n).flatMap f) : Multiset Site) = ∑ i : Fin n, (↑(f i) : Multiset Site) := by
  rw [flat_sum _ List.nodup_range, List.toFinset_range, Finset.sum_range]

private theorem grid_sum (m k : ℕ) (b : List Bool) :
    (↑(array table m k b) : Multiset Site) = ∑ u : Positions.Box m k,
      (block (flags b u)).map (place (shift table m k u.1 u.2)) := by
  rw [array, range_flat, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [range_flat]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Multiset.map_coe]
  exact congrArg (Multiset.map _) (Multiset.coe_toList _)

variable [NeZero m] [NeZero k]

/-- The subdivided paths before moving the terminal. -/
def wires (m k : ℕ) (b : List Bool) := paths m k b (baseX m k, 1702500)

/-- For positive dimensions, the cut position in the translated wiring. -/
def openingAt (m k : ℕ) [NeZero m] [NeZero k] (b : List Bool) :
    (wires m k b).Vertex := cut m k b (baseX m k)

/-- For positive dimensions, the site emitted at a vertex after the cut and extension. -/
def entry (m k : ℕ) [NeZero m] [NeZero k] (b : List Bool) :=
  Paths.site (Medial.advance (diagram m k b)) (openingAt m k b)

private theorem wire_sum (b : List Bool) (u : Positions.Box m k) (t : Token (flags b u))
    (q : Kind) :
    let p := wires m k b
    let σ := Medial.advance (diagram m k b)
    let i := (q, lineAt b u t)
    (↑(rows (breakAt (flags b u) t q) ((localData (flags b u) t q).move (0, 1702500))) :
      Multiset Site).map (place (shift table m k u.1 u.2)) =
      ∑ j : Fin ((p.mid i).length + 2), Paths.batch σ (openingAt m k b) ⟨i, j⟩ := by
  intro p σ i
  rw [Multiset.map_coe]
  exact Paths.rows_eq (opening (m := m) (k := k) b (baseX m k)) (moves _)
    ((weave m k b).distinct _) i _ _ _ (break_iff b u t q) (tape_eq b u t q)

/-- In positive dimensions the array contributes precisely the
batches of the wiring. -/
theorem batches (m k : ℕ) [NeZero m] [NeZero k] (b : List Bool) :
    (↑(array table m k b) : Multiset Site) =
      ∑ x, Paths.batch (Medial.advance (diagram m k b)) (openingAt m k b) x := by
  rw [grid_sum, Fintype.sum_sigma]
  conv_rhs => rw [Fintype.sum_prod_type, Finset.sum_comm, sum_lines]
  refine Finset.sum_congr rfl ?_
  intro u _
  simp only [block, ← Multiset.mapAddMonoidHom_apply, map_sum]
  apply Finset.sum_congr rfl
  intro t _
  exact Finset.sum_congr rfl fun q _ => wire_sum b u t q

/-- For positive dimensions, the entry immediately after the cut is the root site of the table. -/
theorem start (m k : ℕ) [NeZero m] [NeZero k] (b : List Bool) :
    entry m k b ((wires m k b).advance (openingAt m k b)) = root table m k := by
  let p := wires m k b
  let v := openingAt m k b
  have h : Paths.Opening v := opening b _
  have he : p.atVertex (Paths.exit v) = (baseX m k + 10000, 0) :=
    (lead (m := m) (k := k) b (baseX m k)).2
  rw [entry, Paths.site, h.root_incident]
  change (⟨Paths.coord v (p.advance v), Paths.coord v (Paths.exit v), .terminal⟩ : Site) = _
  rw [Paths.coord, ite_eq_left rfl, Paths.coord, ite_eq_right h.exit_ne, he]
  simp [root, shift, baseX, show table.attach = (10000, 0) from rfl]

/-- For positive dimensions there exists a list of all vertices without repetitions whose
entries are the root site followed by the row-major array. -/
theorem enumerated (m k : ℕ) [NeZero m] [NeZero k] (b : List Bool) :
    ∃ l : List (wires m k b).Vertex, l.Nodup ∧ (∀ i, i ∈ l) ∧
      l.map (entry m k b) = root table m k :: array table m k b :=
  Paths.enumeration (d := draw table m k b) (start m k b) (batches m k b)

end MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.Streets

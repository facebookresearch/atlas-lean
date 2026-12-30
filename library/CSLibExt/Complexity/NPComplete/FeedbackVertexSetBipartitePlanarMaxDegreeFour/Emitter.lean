/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour.Guards

/-!
# Fixed loops for the edge list

Enumerate disk offsets in row-major cells. The first pass emits the internal links, and
the second pass visits ordered pairs of disks, emitting two links for each board edge.
-/

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour.Cell

open List

/-- Concatenate the output lists over a rectangular grid, in row-major order. -/
@[expose] public def rectangle {A : Type} (m n : ℕ) (f : ℕ → ℕ → List A) : List A :=
  (range m).flatMap fun i => (range n).flatMap (f i)

/-- Within each cell concatenate one list per disk, using the fixed offset order. -/
@[expose] public noncomputable def each {A : Type} (m n : ℕ) (f : ℕ → ℕ → Offset → List A) :=
  rectangle m n fun i j => offsets.flatMap (f i j)

/-- The first pass emits all sixteen internal links of a disk. -/
@[expose] public noncomputable def localPairs (n i j : ℕ) (o : Offset) : List (ℕ × ℕ) :=
  (finRange 16).map fun k =>
    (label n i j o (Fan.internal k).1, label n i j o (Fan.internal k).2)

/-- The second pass emits two copies of the port link when the edge test succeeds. -/
@[expose] public noncomputable def crossPairs (m n : ℕ) (bits : List Bool)
    (i j : ℕ) (o : Offset) (k l : ℕ) (o' : Offset) : List (ℕ × ℕ) :=
  if test m n bits i j o k l o' then
    let wire := (label n i j o (Fan.port (Board.ports o o').1),
      label n k l o' (Fan.port (Board.ports o o').2))
    [wire, wire]
  else []

private theorem flat_range {A : Type} {n : ℕ} (f : ℕ → List A) :
    (range n).flatMap f = (finRange n).flatMap (fun i => f i.val) := by
  have he : (finRange n).map Fin.val = range n := by
    apply ext_getElem (by simp)
    intro i h₁ h₂
    simp
  rw [← he, flatMap_map]

/-- A raw rectangular loop agrees with enumeration of the typed cell indices. -/
public theorem rectangle_eq {A : Type} (m n : ℕ) (f : ℕ → ℕ → List A) :
    rectangle m n f = (cells m n).flatMap fun z => f z.1.val z.2.val := by
  change (range m).flatMap (fun i => (range n).flatMap (f i)) =
    ((finRange m).flatMap fun i => (finRange n).map (Prod.mk i)).flatMap _
  rw [flat_range, flatMap_assoc]
  apply flatMap_congr
  intro i _
  rw [flat_range, flatMap_map]

private theorem each_eq {A : Type} {m n : ℕ} (f : Disk m n → List A)
    (g : ℕ → ℕ → Offset → List A)
    (h : ∀ (z : Index m n) o, f (unpack.symm (z, o)) = g z.1.val z.2.val o) :
    (nodes m n).flatMap f = each m n g := by
  unfold each nodes
  rw [rectangle_eq, flatMap_map]
  change ((cells m n).flatMap fun z => offsets.map (Prod.mk z)).flatMap _ = _
  rw [flatMap_assoc]
  apply flatMap_congr
  intro z _
  rw [flatMap_map]
  exact flatMap_congr fun o _ => h z o

private theorem expand {A B : Type} (L : List A) (p : A → Bool) (f : A → B) :
    (((L.filter p) ×ˢ [false, true]).map (fun e => f e.1)) =
      L.flatMap fun e => if p e then [f e, f e] else [] := by
  change ((L.filter p).flatMap fun e => [(e, false), (e, true)]).map _ = _
  induction L with
  | nil => rfl
  | cons a l ih =>
    rw [filter_cons, flatMap_cons]
    cases he : p a <;> simp [ih]

/-- For every matrix payload the two fixed loops emit precisely the link list used by
the numbering isomorphism. -/
public theorem pairs_eq (m n : ℕ) (bits : List Bool) :
    pairs (matrix m n bits) = each m n (localPairs n) ++
      each m n (fun i j o => each m n (crossPairs m n bits i j o)) := by
  classical
  have prod {A B : Type} (x : List A) (y : List B) : x ×ˢ y =
      x.flatMap (fun a => y.map (Prod.mk a)) := rfl
  unfold pairs Board.links
  let wire (e : Disk m n × Disk m n) :=
    ((number (e.1, Fan.port (Board.ports e.1 e.2).1)).val,
      (number (e.2, Fan.port (Board.ports e.1 e.2).2)).val)
  rw [expand _ _ wire, prod, prod, map_flatMap, flatMap_assoc]
  unfold wire
  apply congrArg₂ List.append
  · apply each_eq
    intro z o
    simp only [map_map, Function.comp_def, numbered, localPairs]
  · apply each_eq
    intro z o
    rw [flatMap_map]
    apply each_eq
    intro w o'
    have he : Board.ports (unpack.symm (z, o)) (unpack.symm (w, o')) = Board.ports o o' := by
      cases o <;> cases o' <;> rfl
    simp only [crossPairs, he, numbered, decide_eq_true_eq, test_iff]

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour.Cell

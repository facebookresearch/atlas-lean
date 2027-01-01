/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.MarkCode
public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.Caps

/-!
# From vertex numbers to macro points

The cap block precedes the rows, and each center expands into two consecutive rows.
Hence quotient by the combined row length recovers the corresponding pair index.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness.Code

variable {X : Type} {c : X → Word} {n : X → ℕ} {a b : ∀ x, Vertex (n x)}

/-- The ordinal of a vertex is available. -/
def Indexed (c : X → Word) (a : ∀ x, Vertex (n x)) := Counts c (fun x => (number _ (a x)).val)

/-- Keep an indexed vertex under one more frame. -/
theorem Indexed.up (h : Indexed c a) (m : X → ℕ) :
    Indexed (n := n ∘ Sigma.fst) (push c m) (fun u => a u.1) := Counts.up h m

/-- Compare vertices by comparing their ordinals. -/
theorem Indexed.eq (h : Indexed c a) (k : Indexed c b) : Checks c (fun x => a x = b x) :=
  (Counts.eq h k).congr fun _ => Fin.ext_iff.symm.trans (number _).injective.eq_iff

/-- An available number identifies an indexed vertex by the inverse numbering. -/
theorem unrank {i : ∀ x, Fin (count (n x))} (hi : Counts c (fun x => (i x).val)) :
    Indexed (n := n) c (fun x => (number _).symm (i x)) :=
  hi.congr fun _ => by rw [Equiv.apply_symm_apply]

/-- Compute the ordinal of a cap vertex from its cap number and its fan position. -/
theorem capIndex (hn : Counts c n) {u : ∀ x, Fin (n x)} {i : ∀ x, Pos (n x)}
    (hu : Counts c (fun x => (u x).val)) (hi : Counts c (fun x => (i x).val)) :
    Indexed (n := n) c (fun x => tip (u x) (i x)) := by
  have h₀ : Checks c (fun x => i x = 0) :=
    (hi.eq (num _ 0)).congr fun _ => by rw [Fin.ext_iff]; rfl
  have h₁ : Checks c (fun x => i x = 1) :=
    (hi.eq (num _ 1)).congr fun _ => by rw [Fin.ext_iff]; rfl
  have hj : Counts c (fun x => (Equiv.swap 0 1 (i x)).val) := by
    apply (h₀.count (num _ 1) (h₁.count (num _ 0) hi)).congr
    intro x
    rw [Equiv.swap_apply_def]
    split_ifs <;> rfl
  exact hj.add ((hn.depth.add (num c 2)).mul hu)

/-- Compute the ordinal of a row vertex from the pair, fixed row and column. -/
theorem rowIndex (hn : Counts c n) {e : ∀ x, Slot (n x)} {i : ∀ x, Step (n x)}
    (he : Counts c (fun x => (e x).val)) (r : Bool) (hi : Counts c (fun x => (i x).val)) :
    Indexed (n := n) c (fun x => rowPt (e x) r (i x)) := by
  have w := hn.span.add (num c 1)
  have j := hi.add (w.mul (num c (finTwoEquiv.symm r).val))
  exact (hn.mul (hn.depth.add (num _ 2))).add (j.add (((num _ 2).mul w).mul he))

/-- Recover a vertex's macro index, including when it belongs to a row. -/
theorem Indexed.anchor (h : Indexed c a) (hn : Counts c n) :
    Marked (n := n) c (fun x => mark (a x)) := by
  have B := hn.mul (hn.depth.add (num c 2))
  have D := (num c 2).mul (hn.span.add (num c 1))
  apply ((Counts.lt h B).count h (B.add ((Counts.sub h B).div D))).congr
  intro x
  dsimp only
  cases a x with
  | inl v =>
    have hv : (number _ (.inl v)).val < n x * (depth (n x) + 2) := (finProdFinEquiv v).isLt
    rw [ite_eq_left hv]
    rfl
  | inr u =>
    let j := finProdFinEquiv (finTwoEquiv.symm u.2.1,u.2.2)
    let l := n x * (depth (n x) + 2)
    let d := 2 * (span (n x) + 1)
    let k := j.val + d * u.1.val
    change (if l + k < l then l + k else l + (l + k - l) / d) = l + u.1.val
    rw [ite_eq_right (Nat.not_lt_of_ge (Nat.le_add_right _ _)),Nat.add_sub_cancel_left]
    unfold k
    rw [Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt j.isLt),Nat.div_eq_of_lt j.isLt,Nat.zero_add]

end MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness.Code

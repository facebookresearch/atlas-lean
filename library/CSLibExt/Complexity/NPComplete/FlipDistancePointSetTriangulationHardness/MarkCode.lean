/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.Coordinate

/-!
# Numbering the macro points and reading their coordinates

The first block enumerates all cap points in their original hull order. The second
block enumerates one center for each Karp pair, before either row has been expanded.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness.Code

/-- Number of macro points including one center per pair. -/
def blocks (n : ℕ) := n * (depth n + 2) + pairsCount n

/-- Row-major enumeration of the hull followed by the pair indices. -/
def serial (n : ℕ) : Mark n ≃ Fin (blocks n) :=
  (Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans finSumFinEquiv

variable {X Y : Type} {c : X → Word} {d : Y → Word} {n : X → ℕ} {t : ∀ x, Coeff (n x)}
  {a b : ∀ x, Mark (n x)}

/-- All three interpolation coefficients are available as unary counts. -/
def Params (c : X → Word) (t : ∀ x, Coeff (n x)) := ∀ i, Counts c (fun x => (t x i).val)

/-- Read the macro point by its position in `serial`. -/
def Marked (c : X → Word) (a : ∀ x, Mark (n x)) :=
  Counts c (fun x => (serial _ (a x)).val)

/-- Pull available coefficients back to a family supplying the old input. -/
theorem Params.pull (h : Params c t) {u : Y → X} (e : Writes d (fun y => c (u y))) :
    Params (n := fun y => n (u y)) d (fun y => t (u y)) := fun i => (h i).pull e

/-- Keep the coefficients under one additional index frame. -/
theorem Params.up (h : Params c t) (m : X → ℕ) :
    Params (X := Σ x, Fin (m x)) (n := n ∘ Sigma.fst) (push c m)
      (fun y i => t y.1 i) := fun i => (h i).up m

/-- Keep a macro point under one additional index frame. -/
theorem Marked.up (h : Marked c a) (m : X → ℕ) :
    Marked (n := fun y => n y.1) (push c m) (fun y => a y.1) := Counts.up h m

/-- Equality of macro points is equality of their serial numbers. -/
theorem Marked.eq (h : Marked c a) (k : Marked c b) : Checks c (fun x => a x = b x) :=
  (Counts.eq h k).congr fun _ => Fin.ext_iff.symm.trans (serial _).injective.eq_iff

/-- Construct the macro index of a center. -/
theorem center (hn : Counts c n) {e : ∀ x, Slot (n x)} (he : Counts c (fun x => (e x).val)) :
    Marked (n := n) c (fun x => .inr (e x)) := (hn.mul (hn.depth.add (num _ 2))).add he

/-- Construct the macro index of a hub. -/
theorem poleIndex (hn : Counts c n) {u : ∀ x, Fin (n x)} (hu : Counts c (fun x => (u x).val)) :
    Marked (n := n) c (fun x => .inl (hub (u x))) :=
  (num c 0).add ((hn.depth.add (num _ 2)).mul hu)

/-- Compute a hull abscissa from the two ordinal components. -/
theorem abscissa (hn : Counts c n) {v : ∀ x, Hull (n x)}
    (hu : Counts c (fun x => (v x).1.val)) (hi : Counts c (fun x => (v x).2.val)) :
    Signed c (fun x => baseX (v x)) :=
  ((hn.stride.mul (hu.add (num _ 1))).int.add
    ((hi.eq (num _ 1)).int (int c 1) (int c 0))).sub (hi.sub (num _ 1)).int

/-- Compute the unscaled abscissa of a hub. -/
theorem hubX (hn : Counts c n) {u : ∀ x, Fin (n x)} (hu : Counts c (fun x => (u x).val)) :
    Signed c (fun x => baseX (hub (u x))) :=
  abscissa (v := fun x => hub (u x)) hn hu (num _ 0)

private theorem interpolation (hn : Counts c n) (ht : Params c t) {e : ∀ x, Slot (n x)}
    (he : Counts c (fun x => (e x).val)) :
    XY c (fun x => macroPt (t x) (.inr (e x))) := by
  have h₁ := hubX (u := fun x => (e x).lo) hn (lo (e := e) hn he)
  have h₂ := hubX (u := fun x => (e x).hi) hn (hi (e := e) hn he)
  have a : XY c (fun x => parabola (baseX (hub (e x).lo))) := ⟨h₁,h₁.pow 2⟩
  have b : XY c (fun x => parabola (baseX (hub (e x).hi))) := ⟨h₂,h₂.pow 2⟩
  have h := hn.scale.add (((ht 0).add ((ht 1).mul he)).add ((ht 2).mul (he.pow 2)))
  exact (a.smul (((num _ 3).mul hn.scale).sub h).int).add (b.smul h.int)

/-- Compute the scaled integer macro coordinates, using the pair table in the center block. -/
theorem Marked.point (ha : Marked c a) (hn : Counts c n) (ht : Params c t) :
    XY c (fun x => macroPt (t x) (a x)) := by
  let L := Σ x, {v : Hull (n x) // a x = .inl v}
  let R := Σ x, {e : Slot (n x) // a x = .inr e}
  let B (x) := n x * (depth (n x) + 2)
  have hB : Counts c B := hn.mul (hn.depth.add (num c 2))
  apply XY.branch (Counts.lt ha hB) (fun y : L => y.1) (fun y : R => y.1)
  · intro x hx
    cases h : a x with
    | inl v => exact ⟨⟨x,v,h⟩,rfl⟩
    | inr e =>
      rw [h] at hx
      exact (Nat.not_lt_of_ge (Nat.le_add_right (B x) e.val) hx).elim
  · intro x hx
    cases h : a x with
    | inr e => exact ⟨⟨x,e,h⟩,rfl⟩
    | inl v => rw [h] at hx; exact (hx (finProdFinEquiv v).isLt).elim
  · let u (y : L) := y.1
    let v (y : L) := y.2.val
    have old := input (c ∘ u)
    have m := hn.pull (u := u) old
    have h : Counts (c ∘ u) (fun y => (finProdFinEquiv (v y)).val) := by
      apply (Counts.pull ha (u := u) old).congr
      intro y
      dsimp only [u]
      rw [y.2.property]
      rfl
    have ij := product (v := v) (m.depth.add (num _ 2)) h
    have z := abscissa (v := v) m ij.1 ij.2
    have q : XY (c ∘ u) (fun y => parabola (baseX (v y))) := ⟨z,z.pow 2⟩
    have eq : ∀ y : L, a y.1 = .inl (v y) := fun y => y.2.property
    simp only [Function.comp_def,eq]
    exact q.smul ((num _ 3).mul m.scale).int
  · let u (y : R) := y.1
    let e (y : R) := y.2.val
    have old := input (c ∘ u)
    have he : Counts (c ∘ u) (fun y => (e y).val) := by
      apply ((Counts.pull ha (u := u) old).sub (hB.pull (u := u) old)).congr
      intro y
      dsimp only [u]
      rw [y.2.property]
      exact Nat.add_sub_cancel_left _ _
    have eq : ∀ y : R, a y.1 = .inr (e y) := fun y => y.2.property
    simp only [Function.comp_def,eq]
    exact interpolation (e := e) (hn.pull (u := u) old) (ht.pull (u := u) old) he

end MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness.Code

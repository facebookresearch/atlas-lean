/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.VertexCode
public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.Tangent

/-!
# Reading the coordinates and initial heights

Inside the second block, quotient and remainder give the pair index and the point's
position within its two rows. The remaining computation uses signed arithmetic only.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness.Code

variable {X : Type} {c : X → Word} {n : X → ℕ} {t : ∀ x, Coeff (n x)} {a : ∀ x, Vertex (n x)}

private theorem rowShift (hn : Counts c n) {e : ∀ x, Slot (n x)} {i : ∀ x, Step (n x)}
    {r : X → Bool} (he : Counts c (fun x => (e x).val)) (hr : Checks c (fun x => r x = true))
    (hi : Counts c (fun x => (i x).val)) :
    XY c (fun x => shift (rowPt (e x) (r x) (i x))) := by
  have z := hn.bound.int.pow 12
  have dx := hi.int.mul (z.pow 3)
  have dy := (z.pow 5).add (hi.int.mul (hi.int.sub hn.span.int))
  have l := hubX (u := fun x => (e x).lo) hn (lo (e := e) hn he)
  have h := hubX (u := fun x => (e x).hi) hn (Code.hi (e := e) hn he)
  exact ⟨dx,((l.add h).mul dx).add (hr.int dy dy.neg)⟩

private theorem displace (hn : Counts c n) (ha : Indexed c a) :
    XY c (fun x => shift (a x)) := by
  let L := Σ x, {p : Hull (n x) // a x = .inl p}
  let R := Σ x, {q : Slot (n x) × Bool × Step (n x) // a x = .inr q}
  let B (x) := n x * (depth (n x) + 2)
  have hB : Counts c B := hn.mul (hn.depth.add (num c 2))
  apply XY.branch (Counts.lt ha hB) (fun y : L => y.1) (fun y : R => y.1)
  · intro x hx
    cases h : a x with
    | inl p => exact ⟨⟨x,p,h⟩,rfl⟩
    | inr q =>
      rw [h] at hx
      exact (Nat.not_lt_of_ge (Nat.le_add_right (B x) _) hx).elim
  · intro x hx
    cases h : a x with
    | inr q => exact ⟨⟨x,q,h⟩,rfl⟩
    | inl p => rw [h] at hx; exact (hx (finProdFinEquiv p).isLt).elim
  · have eq : ∀ y : L, a y.1 = .inl y.2.val := fun y => y.2.property
    simp only [Function.comp_def,eq,shift]
    exact ⟨int _ 0,int _ 0⟩
  · let u (y : R) := y.1
    let q (y : R) := y.2.val
    let v (y : R) := (finTwoEquiv.symm (q y).2.1,(q y).2.2)
    let w (y : R) := ((q y).1,finProdFinEquiv (v y))
    have old := input (c ∘ u)
    have m := hn.pull (u := u) old
    have h : Counts (c ∘ u) (fun y => (finProdFinEquiv (w y)).val) := by
      apply ((Counts.pull ha (u := u) old).sub (hB.pull (u := u) old)).congr
      intro y
      dsimp only [u]
      rw [y.2.property]
      exact Nat.add_sub_cancel_left _ _
    have d := m.span.add (num _ 1)
    have hw := product (v := w) ((num _ 2).mul d) h
    have hv := product (v := v) d hw.2
    have hr : Checks (c ∘ u) (fun y => (q y).2.1 = true) := by
      apply (hv.1.eq (num _ 1)).congr
      intro y
      dsimp only [v]
      cases (q y).2.1 <;> decide
    have eq : ∀ y : R, a y.1 = .inr (q y) := fun y => y.2.property
    simp only [Function.comp_def,eq]
    exact rowShift (e := fun y => (q y).1) (i := fun y => (q y).2.2) m hw.1 hr hv.2

/-- Read the two integer coordinates given the vertex ordinal, the source size and
all three interpolation coefficients. -/
theorem Indexed.site (ha : Indexed c a) (hn : Counts c n) (ht : Params c t) :
    XY c (fun x => Hardness.site (t x) (a x)) :=
  (((ha.anchor hn).point hn ht).smul ((hn.bound.int.pow 12).pow 6)).add (displace hn ha)

/-- Read the tangent height in the unperturbed initial drawing from the same data. -/
theorem Indexed.floor (ha : Indexed c a) (hn : Counts c n) (ht : Params c t) :
    Signed c (fun x => floorZ (t x) (a x)) := by
  have y := ((ha.anchor hn).point hn ht).1
  exact (((int c 2).mul y).mul (ha.site hn ht).1).sub
    (((hn.bound.int.pow 12).pow 6).mul (y.pow 2))

end MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness.Code

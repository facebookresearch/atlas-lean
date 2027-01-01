/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.Table
public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.Integer

/-!
# Computing a pair of coordinates by cases

Split on whether an ordinal lies in the first block of a sum. Each branch only needs
to compute the coordinates for its own constructor. In particular, a loop with no pair
slots never needs a default element of the empty type.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness.Code

open Cslib.Complexity.PolynomialEncoding.FrameLoop

variable {X Y Z : Type} {c : X → Word} {d : Y → Word} {f g : X → ℤ × ℤ}

/-- A pair of computable signed coordinates on a family of inputs. -/
def XY (c : X → Word) (f : X → ℤ × ℤ) :=
  Signed c (fun x => (f x).1) ∧ Signed c (fun x => (f x).2)

/-- A pair of coordinates remains computable when the new inputs supply the old words. -/
theorem XY.pull (h : XY c f) {u : Y → X} (e : Writes d (fun y => c (u y))) :
    XY d (fun y => f (u y)) := ⟨h.1.pull e,h.2.pull e⟩

/-- Multiply both coordinates by a signed integer. -/
theorem XY.smul {a : X → ℤ} (h : XY c f) (ha : Signed c a) :
    XY c (fun x => a x • f x) := ⟨ha.mul h.1,ha.mul h.2⟩

/-- Add two pairs of signed coordinates. -/
theorem XY.add (h : XY c f) (k : XY c g) : XY c (fun x => f x + g x) :=
  ⟨h.1.add k.1,h.2.add k.2⟩

/-- Compute the determinant of three available points. -/
theorem XY.area {r : X → ℤ × ℤ} (h : XY c f) (k : XY c g) (l : XY c r) :
    Signed c (fun x => Hardness.area (f x) (g x) (r x)) :=
  ((k.1.sub h.1).mul (l.2.sub h.2)).sub ((k.2.sub h.2).mul (l.1.sub h.1))

/-- Available coordinates remain available under one more index frame. -/
theorem XY.up (h : XY c f) (m : X → ℕ) : XY (push c m) (fun u => f u.1) :=
  h.pull (u := Sigma.fst) (outer c m)

private theorem branch {p : X → Prop} {n : X → ℕ} (hp : Checks c p) (l : Y → X) (r : Z → X)
    (hl : ∀ x, p x → ∃ y, l y = x) (hr : ∀ x, ¬ p x → ∃ z, r z = x)
    (a : Counts (c ∘ l) (n ∘ l)) (b : Counts (c ∘ r) (n ∘ r)) : Counts c n := by
  obtain ⟨P,hP,eP⟩ := hp
  obtain ⟨L,hL,eL⟩ := a.unary
  obtain ⟨R,hR,eR⟩ := b.unary
  refine ⟨_,Cslib.Complexity.PolynomialEncoding.PolyCount.length (polyIte hP hL hR),?_⟩
  intro x
  by_cases hx : p x
  · obtain ⟨y,rfl⟩ := hl _ hx
    simp only [eP,hx,↓reduceIte,show L (c (l y)) = _ from eL y,List.length_replicate]
    rfl
  · obtain ⟨z,rfl⟩ := hr _ hx
    simp only [eP,hx,↓reduceIte,show R (c (r z)) = _ from eR z,List.length_replicate]
    rfl

private theorem signed_branch {p : X → Prop} {n : X → ℤ} (hp : Checks c p) (l : Y → X) (r : Z → X)
    (hl : ∀ x, p x → ∃ y, l y = x) (hr : ∀ x, ¬ p x → ∃ z, r z = x)
    (a : Signed (c ∘ l) (n ∘ l)) (b : Signed (c ∘ r) (n ∘ r)) : Signed c n := by
  have ha := branch (n := fun x => (n x).toNat) hp l r hl hr a.toNat b.toNat
  have hb := branch (n := fun x => (-n x).toNat) hp l r hl hr a.neg.toNat b.neg.toNat
  exact ⟨_,_,ha,hb,fun x => (Int.toNat_sub_toNat_neg _).symm⟩

/-- Combine the two constructor computations. The left block is selected by `hp`;
`hl` and `hr` say that every relevant input is covered by its branch. -/
theorem XY.branch {p : X → Prop} (hp : Checks c p) (l : Y → X) (r : Z → X)
    (hl : ∀ x, p x → ∃ y, l y = x) (hr : ∀ x, ¬ p x → ∃ z, r z = x)
    (a : XY (c ∘ l) (f ∘ l)) (b : XY (c ∘ r) (f ∘ r)) : XY c f :=
  ⟨signed_branch hp l r hl hr a.1 b.1,signed_branch hp l r hl hr a.2 b.2⟩

/-- Read the two components of the product numbering by division and remainder. -/
theorem product {m n : X → ℕ} {v : ∀ x, Fin (m x) × Fin (n x)} (hn : Counts c n)
    (hv : Counts c (fun x => (finProdFinEquiv (v x)).val)) :
    Counts c (fun x => (v x).1.val) ∧ Counts c (fun x => (v x).2.val) := by
  constructor
  · apply (hv.div hn).congr
    intro x
    rw [finProdFinEquiv_apply_val,Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt (v x).2.isLt),
      Nat.div_eq_of_lt (v x).2.isLt,Nat.zero_add]
  · apply (hv.mod hn).congr
    intro x
    rw [finProdFinEquiv_apply_val,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (v x).2.isLt]

end MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness.Code

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.InscribedRectangles.MobiusIntersections
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Pair parity for two separated cylinders

Each edge of one cylinder sweeps a triangular prism over every triangle of the other.
Stokes on the product of two triangles gives an integer identity for the two doubled
boundaries. Cancelling the common factor of two *before* reduction gives the parity rule.
-/

@[expose] public noncomputable section

namespace MathlibExt.Geometry.InscribedRectangles.Linking.Cylinder

open Finset

/-- A coordinate strictly orders the two sets in one direction or the other. -/
def Strict (S T : Set Space) : Prop :=
  ∃ i, (∀ x ∈ S, ∀ y ∈ T, x i < y i) ∨ (∀ x ∈ S, ∀ y ∈ T, y i < x i)

/-- Test a predicate on the vertex sets of triangles and of edges on both end cores. -/
def Pieces (A : Cylinder) (P : Set Space → Prop) : Prop :=
  A.Faces (fun a b c ↦ P {a, b, c}) ∧
  ∀ i, i = 0 ∨ i = A.n → ∀ j < A.m, P {A.pt i j, A.pt i (j + 1)}

/-- Each pair of pieces can be strictly separated by a coordinate hyperplane. -/
def Apart (A B : Cylinder) : Prop := A.Pieces (fun S ↦ B.Pieces (Strict S))

/-- The three oriented tetrahedra in the product of the edge `ab` and triangle `pqr`,
mapped to four-space by subtraction. -/
def prism (w : C₃ Space) (a b p q r : Space) : ℤ :=
  w (a-p) (b-p) (b-q) (b-r) - w (a-p) (a-q) (b-q) (b-r) + w (a-p) (a-q) (a-r) (b-r)

/-- Sweep an edge over all triangles of `B`, using the difference map. -/
def trace (B : Cylinder) (w : C₃ Space) (a b : Space) : ℤ := B.area (prism w a b)

/-- The mod-two crossing count of the product of an edge and a cylinder. -/
def flux (B : Cylinder) (a b : Space) : ZMod 2 := B.trace crossing a b

/-- Pull a comparison cochain back along negation of the difference vector. -/
def reverse (w : C₃ Space) : C₃ Space := fun a b c d ↦ w (-a) (-b) (-c) (-d)

private def diff (w : C₃ Space) (a b c d e : Space) :=
  w b c d e - w a c d e + w a b d e - w a b c e + w a b c d

private lemma sign {S T : Set Space} (h : Strict S T) :
    ∃ i v, ∀ x ∈ S, ∀ y ∈ T, cut (x-y) i = v ∧ cut (y-x) i = 1 - v := by
  obtain ⟨i, hs | hs⟩ := h
  · refine ⟨i, 1, fun x hx y hy ↦ ?_⟩
    simp [cut, sub_neg, hs x hx y hy, (hs x hx y hy).not_gt]
  · refine ⟨i, 0, fun x hx y hy ↦ ?_⟩
    simp [cut, sub_neg, hs x hx y hy, (hs x hx y hy).not_gt]

private lemma local_closed {S T : Set Space} (h : Strict S T)
    ⦃a b c d e p q r s t : Space⦄ (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hd : d ∈ S) (he : e ∈ S) (hp : p ∈ T) (hq : q ∈ T) (hr : r ∈ T) (hs : s ∈ T)
    (ht : t ∈ T) : diff crossing (a-p) (b-q) (c-r) (d-s) (e-t) = 0 := by
  rw [show diff crossing (a-p) (b-q) (c-r) (d-s) (e-t) =
    (cut (b-q) 3 - cut (a-p) 3) * (cut (c-r) 0 - cut (b-q) 0) *
      (cut (d-s) 1 - cut (c-r) 1) * (cut (e-t) 2 - cut (d-s) 2) by
      unfold diff crossing; ring]
  obtain ⟨i, v, hv⟩ := sign h
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;>
    simp only [(hv _ ha _ hp).1, (hv _ hb _ hq).1, (hv _ hc _ hr).1,
      (hv _ hd _ hs).1, (hv _ he _ ht).1, sub_self, zero_mul, mul_zero]

private lemma product_boundary {a b c p q r : Space} (h : Strict {a, b, c} {p, q, r}) :
    prism crossing b c p q r - prism crossing a c p q r + prism crossing a b p q r =
      -cob (fun x y ↦ prism (reverse crossing) x y a b c) p q r := by
  have ha : a ∈ ({a,b,c} : Set Space) := by simp
  have hb : b ∈ ({a,b,c} : Set Space) := by simp
  have hc : c ∈ ({a,b,c} : Set Space) := by simp
  have hp : p ∈ ({p,q,r} : Set Space) := by simp
  have hq : q ∈ ({p,q,r} : Set Space) := by simp
  have hr : r ∈ ({p,q,r} : Set Space) := by simp
  have e₁ := local_closed h ha hb hc hc hc hp hp hp hq hr
  have e₂ := local_closed h ha hb hb hc hc hp hp hq hq hr
  have e₃ := local_closed h ha hb hb hb hc hp hp hq hr hr
  have e₄ := local_closed h ha ha hb hc hc hp hq hq hq hr
  have e₅ := local_closed h ha ha hb hb hc hp hq hq hr hr
  have e₆ := local_closed h ha ha ha hb hc hp hq hr hr hr
  unfold diff at e₁ e₂ e₃ e₄ e₅ e₆
  simp only [cob, prism, reverse, neg_sub]
  linear_combination e₁ - e₂ + e₃ + e₄ - e₅ + e₆

private lemma trace_boundary (B : Cylinder) {a b c : Space}
    (h : B.Faces (fun p q r ↦ Strict {a, b, c} {p, q, r})) :
    cob (B.trace crossing) a b c =
      -(B.area (cob (fun x y ↦ prism (reverse crossing) x y a b c))) := by
  simp only [trace, cob, area, ← sum_sub_distrib, ← sum_add_distrib, ← sum_neg_distrib]
  refine sum_congr rfl fun i hi ↦ sum_congr rfl fun j hj ↦ ?_
  obtain ⟨h₁, h₂⟩ := h i (mem_range.mp hi) j (mem_range.mp hj)
  have e₁ := product_boundary h₁
  have e₂ := product_boundary h₂
  unfold cob at e₁ e₂
  linear_combination e₁ - e₂

/-- Separation of all pieces makes the crossing cochain closed mod two on each triangle. -/
theorem flux_closed {A B : Cylinder} (h : A.Apart B) :
    A.Faces (fun a b c ↦ cob B.flux a b c = 0) := by
  have e {a b c} (hs : B.Faces (fun p q r ↦ Strict {a,b,c} {p,q,r})) :
      cob B.flux a b c = 0 := by
    have hz := congrArg (fun z : ℤ ↦ (z : ZMod 2)) (trace_boundary B hs)
    rw [area_cob] at hz
    simp only [cob, Int.cast_add, Int.cast_sub, Int.cast_neg] at hz
    simp only [CharTwo.add_self_eq_zero, sub_zero, neg_zero] at hz
    exact hz
  exact fun i hi j hj ↦ ⟨e (h.1 i hi j hj).1.1, e (h.1 i hi j hj).2.1⟩

private lemma area_interchange (A B : Cylinder) (w : C₃ Space) :
    A.area (fun a b c ↦ -(B.area (cob (fun x y ↦ prism w x y a b c)))) =
      -B.area (cob (A.trace w)) := by
  have swap (s : ℕ) (f : ℕ → ℕ → ℕ → ℤ) :
      ∑ i ∈ range s, ∑ k ∈ range B.n, ∑ l ∈ range (B.m+B.m), f i k l =
        ∑ k ∈ range B.n, ∑ l ∈ range (B.m+B.m), ∑ i ∈ range s, f i k l := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ ↦ sum_comm
  simp only [area, trace, cob, ← sum_neg_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  conv_lhs =>
    arg 2; ext i; rw [swap]
  rw [swap]
  refine sum_congr rfl fun k _ ↦ sum_congr rfl fun l _ ↦ sum_congr rfl fun i _ ↦
    sum_congr rfl fun j _ ↦ ?_
  abel

private lemma integer_pair {A B : Cylinder} (h : A.Apart B) :
    A.period A.n (B.trace crossing) - A.period 0 (B.trace crossing) =
      -(B.period B.n (A.trace (reverse crossing)) - B.period 0 (A.trace (reverse crossing))) := by
  have e := A.area_congr (w := cob (B.trace crossing))
    (v := fun a b c ↦ -(B.area (cob (fun x y ↦ prism (reverse crossing) x y a b c))))
    (fun i hi j hj ↦ ⟨trace_boundary B (h.1 i hi j hj).1.1,
      trace_boundary B (h.1 i hi j hj).2.1⟩)
  rw [area_interchange, area_cob, area_cob] at e
  omega

-- Reversing a comparison changes strict inequalities into weak ones. The following
-- primitive compensates for ties even if some coordinates agree exactly at a vertex.
private def weakCut (x : Space) (i : Fin 4) : ℤ := 1 - cut (-x) i

private def correction (a b c : Space) : ℤ :=
  weakCut a 3 * ((cut a 0 - weakCut a 0) * (cut b 1 - cut a 1) * (cut c 2 - cut b 2) -
    (weakCut b 0 - weakCut a 0) * (cut b 1 - weakCut b 1) * (cut c 2 - cut b 2) +
    (weakCut b 0 - weakCut a 0) * (weakCut c 1 - weakCut b 1) * (cut c 2 - weakCut c 2)) +
    weakCut a 0 * (weakCut b 1 - weakCut a 1) * (weakCut c 2 - weakCut b 2)

private lemma correction_diff {S T : Set Space} (h : Strict S T)
    ⦃a b c d p q r s : Space⦄ (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hp : p ∈ T) (hq : q ∈ T) (hr : r ∈ T) (hs : s ∈ T) :
    crossing (a-p) (b-q) (c-r) (d-s) - reverse crossing (a-p) (b-q) (c-r) (d-s) =
      correction (b-q) (c-r) (d-s) - correction (a-p) (c-r) (d-s) +
      correction (a-p) (b-q) (d-s) - correction (a-p) (b-q) (c-r) := by
  obtain ⟨i, v, hv⟩ := sign h
  obtain ⟨a₁, a₂⟩ := hv _ ha _ hp
  obtain ⟨b₁, b₂⟩ := hv _ hb _ hq
  obtain ⟨c₁, c₂⟩ := hv _ hc _ hr
  obtain ⟨d₁, d₂⟩ := hv _ hd _ hs
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  simp only [reverse, crossing, correction, weakCut, neg_sub]
  rcases this with rfl | rfl | rfl | rfl <;>
    simp only [a₁, a₂, b₁, b₂, c₁, c₂, d₁, d₂, sub_sub_cancel, sub_self, zero_mul,
      mul_zero, zero_add, add_zero] <;> ring

private def edgeCorrection (a b p q : Space) :=
  correction (a-p) (b-p) (b-q) - correction (a-p) (a-q) (b-q)

private lemma prism_correction {a b p q r : Space} (h : Strict {a,b} {p,q,r}) :
    prism crossing a b p q r - prism (reverse crossing) a b p q r =
      correction (b-p) (b-q) (b-r) - correction (a-p) (a-q) (a-r) -
        cob (edgeCorrection a b) p q r := by
  have ha : a ∈ ({a,b} : Set Space) := by simp
  have hb : b ∈ ({a,b} : Set Space) := by simp
  have hp : p ∈ ({p,q,r} : Set Space) := by simp
  have hq : q ∈ ({p,q,r} : Set Space) := by simp
  have hr : r ∈ ({p,q,r} : Set Space) := by simp
  have e₁ := correction_diff h ha hb hb hb hp hp hq hr
  have e₂ := correction_diff h ha ha hb hb hp hq hq hr
  have e₃ := correction_diff h ha ha ha hb hp hq hr hr
  unfold prism cob edgeCorrection
  linear_combination e₁ - e₂ + e₃

private def potential (B : Cylinder) (a : Space) : ℤ :=
  B.area (fun p q r ↦ correction (a-p) (a-q) (a-r))

private lemma trace_correction (B : Cylinder) {a b : Space}
    (h : B.Faces (fun p q r ↦ Strict {a, b} {p, q, r})) :
    B.trace crossing a b - B.trace (reverse crossing) a b =
      B.potential b - B.potential a - B.area (cob (edgeCorrection a b)) := by
  simp only [trace, potential, area, ← sum_sub_distrib]
  refine sum_congr rfl fun i hi ↦ sum_congr rfl fun j hj ↦ ?_
  obtain ⟨h₁, h₂⟩ := h i (mem_range.mp hi) j (mem_range.mp hj)
  linear_combination prism_correction h₁ - prism_correction h₂

private lemma period_reverse {A B : Cylinder} (h : A.Apart B) (i : ℕ)
    (hi : i = 0 ∨ i = A.n) :
    Int.cast (A.period i (B.trace (reverse crossing))) = A.period i B.flux := by
  have e : A.period i B.flux - Int.cast (A.period i (B.trace (reverse crossing))) =
      ∑ j ∈ range A.m, ((B.potential (A.pt i (j+1)) : ZMod 2) - B.potential (A.pt i j)) := by
    simp only [period, flux, Int.cast_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun j hj ↦ ?_
    rw [← Int.cast_sub, trace_correction B (h.2 i hi j (mem_range.mp hj)).1, area_cob]
    simp only [Int.cast_sub, Int.cast_add]
    simp only [CharTwo.add_self_eq_zero, sub_zero]
  have hl : A.pt i A.m = A.pt i 0 := by simpa using A.double i hi 0
  rw [sum_range_sub (fun j ↦ (B.potential (A.pt i j) : ZMod 2)), hl, sub_self] at e
  exact (sub_eq_zero.mp e).symm

/-- The total parity of the four end-core links of separated doubled cylinders is zero. -/
theorem pair_parity {A B : Cylinder} (h : A.Apart B) (h' : B.Apart A) :
    A.period A.n B.flux + B.period B.n A.flux = A.period 0 B.flux + B.period 0 A.flux := by
  have e := congrArg (fun z : ℤ ↦ (z : ZMod 2)) (integer_pair h)
  have cast (i : ℕ) : Int.cast (A.period i (B.trace crossing)) = A.period i B.flux := by
    simp only [period, flux, Int.cast_sum]
  simp only [Int.cast_sub, Int.cast_neg, cast, period_reverse h' B.n (Or.inr rfl),
    period_reverse h' 0 (Or.inl rfl)] at e
  linear_combination e

end MathlibExt.Geometry.InscribedRectangles.Linking.Cylinder

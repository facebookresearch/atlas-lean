/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.StripPackingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# STRIP PACKING belongs to NP

A certificate for a strip packing instance `(R, W, H)` is a list `P : List (ℕ × ℕ)` of the
lower-left corners `(x_j, y_j)` of the rectangles `(w_j, h_j)` of `R`. The verifier checks on the
decoded instance and certificate that

* every rectangle of `R` has positive width and height;
* `P` has the same length as `R`, and every rectangle fits inside `[0, W] × [0, H]`, meaning
  `x_j + w_j ≤ W` and `y_j + h_j ≤ H`;
* every two rectangles with indices `a < b` are separated horizontally or vertically:
  `x_a + w_a ≤ x_b`, `x_b + w_b ≤ x_a`, `y_a + h_a ≤ y_b`, or `y_b + h_b ≤ y_a`.

The main steps:

* `polyCheck`: this check is raw polynomial-time.
* `length_encode_le`: a list of corners satisfying the last two conditions has coordinates at most
  `W` and `H`. Hence a yes-instance whose canonical encoding has `N` bits has an accepted
  certificate whose encoding has at most `N (2 N + 1)` bits.
* `stripPacking_mem_NP`: `mem_NP_of_polyRaw` handles the decoding and gives membership in NP.
-/

namespace MetaMathlibExt.Complexity.NPComplete.StripPacking

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-- The list `P` places the rectangles of the instance `(R, W, H)`: it is as long as `R`, every
rectangle with its lower-left corner at the corresponding entry of `P` lies in `[0, W] × [0, H]`,
and every two rectangles are separated horizontally or vertically. This is the condition on the
list of placements in `StripPackingFeasible`. -/
private def Places (i : StripPackingInstance) (P : List (ℕ × ℕ)) : Prop :=
  P.length = i.1.length ∧
    (∀ j < i.1.length, (P.getD j (0, 0)).1 + (i.1.getD j (0, 0)).1 ≤ i.2.1 ∧
      (P.getD j (0, 0)).2 + (i.1.getD j (0, 0)).2 ≤ i.2.2) ∧
    ∀ a < i.1.length, ∀ b < i.1.length, a < b →
      (P.getD a (0, 0)).1 + (i.1.getD a (0, 0)).1 ≤ (P.getD b (0, 0)).1 ∨
      (P.getD b (0, 0)).1 + (i.1.getD b (0, 0)).1 ≤ (P.getD a (0, 0)).1 ∨
      (P.getD a (0, 0)).2 + (i.1.getD a (0, 0)).2 ≤ (P.getD b (0, 0)).2 ∨
      (P.getD b (0, 0)).2 + (i.1.getD b (0, 0)).2 ≤ (P.getD a (0, 0)).2

attribute [local fun_prop] PolyRaw.le

open Classical in
/-- The check that an instance is well formed and that a list places its rectangles is raw
polynomial-time. -/
private theorem polyCheck : PolyRaw fun z : StripPackingInstance × List (ℕ × ℕ) =>
    decide (WellFormed z.1 ∧ Places z.1 z.2) := by
  have hrange (n : ℕ) (p : ℕ → Prop) : (∀ j < n, p j) ↔ ∀ j ∈ List.range n, p j := by simp
  have himp (a b : ℕ) (p : Prop) : (a < b → p) ↔ b ≤ a ∨ p := by rw [← Nat.not_lt]; tauto
  simp only [WellFormed, Places, hrange]
  simp only [himp, Bool.decide_and, Bool.decide_or, List.decide_forall_mem]
  fun_prop

/-- A list that places the rectangles of an instance has an encoding of at most `N (2 N + 1)` bits,
where `N` is the length of the canonical encoding of the instance. -/
private theorem length_encode_le {i : StripPackingInstance} {P : List (ℕ × ℕ)} (hP : Places i P) :
    (bitEncode P).length ≤ (bitEncode i).length * (2 * (bitEncode i).length + 1) := by
  obtain ⟨hlen, hfit, -⟩ := hP
  have hn : P.length ≤ (bitEncode i).length :=
    hlen ▸ (PolyRaw.length_le_encode_list i.1).trans (PolyRaw.length_encode_fst_le i)
  refine (PolyRaw.length_encode_list_le P (bitEncode i).length fun p hp => ?_).trans
    (Nat.mul_le_mul_right _ hn)
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
  have h := hfit j (hlen ▸ hj)
  rw [List.getD_eq_getElem _ _ hj] at h
  have h₁ := PolyRaw.length_encode_nat_mono (Nat.le_of_add_right_le h.1)
  have h₂ := PolyRaw.length_encode_nat_mono (Nat.le_of_add_right_le h.2)
  have hWH := PolyRaw.length_encode_snd_le i
  rw [PolyRaw.length_encode_prod] at hWH ⊢
  omega

/-- **STRIP PACKING belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem stripPacking_mem_NP :
    stripPackingDec ∈ Cslib.Complexity.NP := by
  classical
  have hc := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have hd := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ StripPackingFeasible i)
    (polyCanonical_prod (polyCanonical_list hc) hc) (polyDecodable_prod (polyDecodable_list hd) hd)
    (polyCanonical_list hc) (polyDecodable_list hd) (fun x => ?_) polyCheck
    (fun i P h => (of_decide_eq_true h).imp_right fun h => ⟨P, h⟩)
    (Polynomial.X * (2 * Polynomial.X + 1))
    fun i ⟨hi, P, hP⟩ => ⟨P, decide_eq_true ⟨hi, hP⟩, by simpa using length_encode_le hP⟩
  cases hx : bitDecode (α := StripPackingInstance) x <;> simp [stripPackingDec, hx]

end MetaMathlibExt.Complexity.NPComplete.StripPacking

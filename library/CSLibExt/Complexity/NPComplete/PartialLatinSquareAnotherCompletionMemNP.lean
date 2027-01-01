/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PartialLatinSquareAnotherCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# PARTIAL LATIN SQUARE: ANOTHER COMPLETION belongs to NP

This module proves `partialLatinSquareAnotherCompletion_mem_NP`. Method: the certificate is the
other completion, and the verifier is a Boolean check on the decoded instance and certificate, so
that `Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw` applies.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.PartialLatinSquareAnotherCompletion

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop

/-- The test that `(n, A)` is a well-formed instance of LATIN SQUARE COMPLETION. -/
private def shapeB (n : ℕ) (A : List (List ℕ)) : Bool :=
  decide (0 < n) && decide (A.length = n) &&
    A.all fun R => decide (R.length = n) && R.all fun e => decide (e < n + 1)

/-- `shapeB` accepts exactly the well-formed instances of LATIN SQUARE COMPLETION. -/
private theorem shapeB_iff {n : ℕ} {A : List (List ℕ)} :
    shapeB n A = true ↔ LatinSquareCompletion.WellFormed (n, A) := by
  simp [shapeB, LatinSquareCompletion.WellFormed, forall_and, and_assoc]

/-- The test that `(n, C)` passes `shapeB`, that at the positions `r, c < n` the matrix `C` agrees
with `M` wherever the entry of `M` is nonzero, and that every row and every column of `C` contains
each of `1, …, n`. -/
private def completesB (n : ℕ) (M C : List (List ℕ)) : Bool :=
  shapeB n C && (List.range C.length).all fun r => (List.range C.length).all fun c =>
    (decide ((M.getD r []).getD c 0 = 0) ||
      decide ((M.getD r []).getD c 0 = (C.getD r []).getD c 0)) &&
    decide (c + 1 ∈ C.getD r []) &&
    decide (r + 1 ∈ (List.range C.length).map fun k => (C.getD k []).getD c 0)

/-- A list of length `n` is a permutation of `1, …, n` when it contains each of these numbers. -/
private theorem perm_of_mem {n : ℕ} {l : List ℕ} (hl : l.length = n) (h : ∀ k < n, k + 1 ∈ l) :
    l.Perm ((List.range n).map (· + 1)) :=
  ((List.nodup_range.map (add_left_injective 1)).subperm fun x hx => by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
    exact h k (List.mem_range.mp hk)).perm_of_length_le (by simp [hl]) |>.symm

/-- `completesB n M` accepts exactly the completions of `(n, M)`. -/
private theorem completesB_iff {n : ℕ} {M C : List (List ℕ)} :
    completesB n M C = true ↔ IsCompletion (n, M) C := by
  simp only [completesB, Bool.and_eq_true, shapeB_iff, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, decide_eq_true_eq, isCompletion_iff, entry_eq_getD]
  refine and_congr_right fun hw => ?_
  obtain ⟨-, hl, hr, -⟩ := hw
  dsimp only at hl hr
  have hrow : ∀ r < n, (C.getD r []).length = n := fun r h => by
    rw [List.getD_eq_getElem _ _ (hl ▸ h)]
    exact hr _ (List.getElem_mem _)
  rw [hl]
  constructor
  · intro h
    have hp : ∀ r < n, (C.getD r []).Perm ((List.range n).map (· + 1)) := fun r hr' =>
      perm_of_mem (hrow r hr') fun c hc => (h r hr' c hc).1.2
    refine ⟨fun r hr' c hc h0 => ?_, fun r hr' c hc => (h r hr' c hc).1.1, C, hl, hr,
      fun _ _ _ _ => .inr rfl, hp, fun c hc => perm_of_mem (by simp) fun r hr' => (h r hr' c hc).2⟩
    have hm := List.getElem_mem (l := C.getD r []) (n := c) (by rwa [hrow r hr'])
    rw [← List.getD_eq_getElem _ 0, h0, (hp r hr').mem_iff] at hm
    simp at hm
  · rintro ⟨h0, ha, D, hDl, hDr, hD, hDrow, hDcol⟩ r hr' c hc
    obtain rfl : C = D := List.ext_getElem (hl.trans hDl.symm) fun r h₁ h₂ => by
      have hC := hr _ (List.getElem_mem h₁)
      refine List.ext_getElem (hC.trans (hDr _ (List.getElem_mem h₂)).symm) fun c h₃ h₄ => ?_
      have := (hD r (hl ▸ h₁) c (hC ▸ h₃)).resolve_left (h0 r (hl ▸ h₁) c (hC ▸ h₃))
      simpa [h₁, h₂, h₃, h₄] using this
    exact ⟨⟨ha r hr' c hc, (hDrow r hr').mem_iff.mpr (by simpa using hc)⟩,
      (hDcol c hc).mem_iff.mpr (by simpa using hr')⟩

/-- The verifier: on an instance `((n, M), L)` and a certificate `C`, the test that `(n, M)` is
well formed, that `L` and `C` complete `M`, and that `C ≠ L`. -/
private def check (z : PartialLatinSquareAnotherCompletionInstance × List (List ℕ)) : Bool :=
  shapeB z.1.1.1 z.1.1.2 && completesB z.1.1.1 z.1.1.2 z.1.2 && completesB z.1.1.1 z.1.1.2 z.2 &&
    !decide (z.2 = z.1.2)

/-- The verifier accepts exactly the well-formed instances with another completion as
certificate. -/
private theorem check_iff {i : PartialLatinSquareAnotherCompletionInstance} {C : List (List ℕ)} :
    check (i, C) = true ↔ WellFormed i ∧ IsCompletion i.1 C ∧ C ≠ i.2 := by
  simp [check, shapeB_iff, completesB_iff, wellFormed_iff, and_assoc]

/-- The verifier is raw polynomial-time. -/
private theorem polyRaw_check : PolyRaw check := by
  unfold check completesB shapeB
  fun_prop

/-- A completion of `(n, M)` has an encoding of length at most `m (2 m (2 m + 1) + 1)` when
`n ≤ m`. -/
private theorem length_encode_le {n m : ℕ} {M C : List (List ℕ)} (h : IsCompletion (n, M) C)
    (hm : n ≤ m) : (bitEncode C).length ≤ m * (2 * (m * (2 * m + 1)) + 1) := by
  obtain ⟨⟨-, hl, hr, hb⟩, -⟩ := (isCompletion_iff _ _).mp h
  refine (PolyRaw.length_encode_list_le C _ fun R hR =>
    (PolyRaw.length_encode_list_le R m fun x hx => ?_).trans
      (Nat.mul_le_mul_right _ ((hr R hR).trans_le hm))).trans
        (Nat.mul_le_mul_right _ (hl.trans_le hm))
  rw [BinaryNatEncoding.length_bitEncode]
  exact Nat.size_le.mpr (((hb R hR x hx).trans hm).trans_lt Nat.lt_two_pow_self)

/-- **PARTIAL LATIN SQUARE: ANOTHER COMPLETION belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem partialLatinSquareAnotherCompletion_mem_NP :
    partialLatinSquareAnotherCompletionDec ∈ Cslib.Complexity.NP := by
  have hc := polyCanonical_list (polyCanonical_list polyCanonical_nat)
  have hd := polyDecodable_list (polyDecodable_list polyDecodable_nat)
  refine mem_NP_of_polyRaw (polyCanonical_prod (polyCanonical_prod polyCanonical_nat hc) hc)
    (polyDecodable_prod (polyDecodable_prod polyDecodable_nat hd) hd) hc hd
    partialLatinSquareAnotherCompletionDec_eq_true_iff polyRaw_check (fun i C h => ?_)
    (.X * (2 * (.X * (2 * .X + 1)) + 1)) fun i ⟨hw, hf⟩ => ?_
  · obtain ⟨hw, h⟩ := check_iff.mp h
    exact ⟨hw, (partialLatinSquareAnotherCompletionFeasible_iff i).mpr ⟨C, h⟩⟩
  · obtain ⟨C, hC⟩ := (partialLatinSquareAnotherCompletionFeasible_iff i).mp hf
    refine ⟨C, check_iff.mpr ⟨hw, hC⟩, ?_⟩
    have hn : i.1.1 ≤ (bitEncode i).length :=
      ((isCompletion_iff _ _).mp ((wellFormed_iff i).mp hw).2).1.2.1 ▸
        (PolyRaw.length_le_encode_list i.2).trans (PolyRaw.length_encode_snd_le i)
    simpa using length_encode_le hC.1 hn

end MetaMathlibExt.Complexity.NPComplete.PartialLatinSquareAnotherCompletion

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# EXACT COVER BY 3-SETS with at most three occurrences per element belongs to NP

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), p. 221, problem [SP2] EXACT COVER BY 3-SETS
(X3C) (comment: remains NP-complete if no element occurs in more than three subsets
[Garey and Johnson, unpublished]).
-/
module

public import CSLibExt.Complexity.NPComplete.ExactCoverBy3SetsThreeOccurrencesDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# EXACT COVER BY 3-SETS with at most three occurrences per element belongs to NP

A certificate for an instance `(q, C)` is a list `S` of lists of numbers, meant to be the members
of an exact cover. The check `check ((q, C), S)` asks that every member of `C` lists three numbers
in increasing order, each below `3q` and in at most three members of `C`; that no member of `C` is
listed twice; that every member of `S` is a member of `C`; that two members of `S` with a common
number are equal; and that the numbers in members of `S` include `0`, unless `q = 0`, and with
every `x` such that `x + 1 < 3q` also `x + 1`.

* `polyRaw_check`: the check is raw polynomial-time
  (`Cslib.Complexity.PolynomialEncoding.PolyRaw`).
* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance with an
  exact cover (the members of `C` that are members of `S`), and an exact cover of a well-formed
  instance is a passing certificate.
* `exactCoverBy3SetsThreeOccurrences_mem_NP`: the problem belongs to NP, by
  `Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw`. An exact cover of a well-formed
  instance `(q, C)` is a sublist of `C`, so a yes-instance has a passing certificate whose encoding
  is no longer than that of the instance.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ExactCoverBy3SetsThreeOccurrences

open MetaMathlibExt BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.ExactCoverBy3Sets
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### The check -/

/-- The check of a certificate `S` against a decoded instance `(q, C)`, on `((q, C), S)`. -/
private def check (z : ExactCoverBy3SetsInstance × List (List ℕ)) : Bool :=
  (z.1.2.all fun s => decide (s.length = 3) &&
    decide (s.Pairwise fun x y => decide (x < y) = true) &&
    s.all fun x => decide (x < 3 * z.1.1) &&
      !decide (3 < (z.1.2.filter fun u => decide (x ∈ u)).length)) &&
  decide (z.1.2.dedup = z.1.2) &&
  (z.2.all fun s => decide (s ∈ z.1.2) &&
    z.2.all fun u => decide (s = u) || s.all fun x => !decide (x ∈ u)) &&
  (decide (z.1.1 = 0) || decide (0 ∈ z.2.flatten)) &&
  z.2.flatten.all fun x => !decide (x + 1 < 3 * z.1.1) || decide (x + 1 ∈ z.2.flatten)

attribute [local fun_prop] PolyRaw.listPairwise in
/-- The check is raw polynomial-time. -/
private theorem polyRaw_check : PolyRaw check := by
  unfold check
  fun_prop

/-- **Soundness.** If a certificate `S` passes the check for an instance, then the instance is well
formed and has an exact cover. -/
private theorem check_sound {i : ExactCoverBy3SetsInstance} {S : List (List ℕ)}
    (h : check (i, S) = true) : WellFormed i ∧ ExactCoverBy3SetsFeasible i := by
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, not_lt, List.all_eq_true, List.dedup_eq_self, List.mem_flatten] at h
  obtain ⟨⟨⟨⟨hC, hnd⟩, hS⟩, h₀⟩, hsucc⟩ := h
  have hcover (x : ℕ) (hx : x < 3 * i.1) : ∃ s ∈ S, x ∈ s := by
    induction x with
    | zero => exact h₀.resolve_left (by omega)
    | succ x ih => exact (hsucc x (ih (by omega))).resolve_left (not_le.mpr hx)
  refine ⟨⟨fun s hs => ⟨(hC s hs).1.1, (hC s hs).1.2.imp Nat.ne_of_lt,
    fun x hx => ((hC s hs).2 x hx).1⟩, fun s hs => (hC s hs).1.2, hnd, fun x hx => ?_⟩,
    i.2.filter fun s => decide (s ∈ S), List.filter_sublist, fun x hx => ?_⟩
  · obtain ⟨s, hs, hxs⟩ := hcover x hx
    exact ((hC s (hS s hs).1).2 x hxs).2
  · obtain ⟨s, hs, hxs⟩ := hcover x hx
    refine ⟨s, ⟨List.mem_filter.mpr ⟨(hS s hs).1, decide_eq_true hs⟩, hxs⟩, ?_⟩
    rintro u ⟨hu, hxu⟩
    have huS : u ∈ S := of_decide_eq_true (List.mem_filter.mp hu).2
    exact (((hS s hs).2 u huS).resolve_right fun h => h x hxs hxu).symm

/-- **Completeness.** If the instance `(q, C)` is well formed and `S` is a sublist of `C` such that
every number below `3q` is in exactly one member of `S`, then `S` passes the check. -/
private theorem check_complete {i : ExactCoverBy3SetsInstance} (hw : WellFormed i)
    {S : List (List ℕ)} (hS : S.Sublist i.2) (hc : ∀ x < 3 * i.1, ∃! s ∈ S, x ∈ s) :
    check (i, S) = true := by
  obtain ⟨hC, hinc, hnd, hocc⟩ := hw
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, not_lt, List.all_eq_true, List.dedup_eq_self, List.mem_flatten]
  refine ⟨⟨⟨⟨fun s hs => ⟨⟨(hC s hs).1, hinc s hs⟩, fun x hx => ?_⟩, hnd⟩, fun s hs =>
    ⟨hS.subset hs, fun u hu => or_iff_not_imp_left.mpr fun hne x hx hxu => hne ?_⟩⟩,
    or_iff_not_imp_left.mpr fun h => (hc 0 (by omega)).exists⟩,
    fun x _ => (le_or_gt _ _).imp_right fun h => (hc (x + 1) h).exists⟩
  · have hlt := (hC s hs).2.2 x hx
    exact ⟨hlt, hocc x hlt⟩
  · exact (hc x ((hC s (hS.subset hs)).2.2 x hx)).unique ⟨hs, hx⟩ ⟨hu, hxu⟩

/-! ### Membership in NP -/

/-- **EXACT COVER BY 3-SETS with at most three occurrences per element belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem exactCoverBy3SetsThreeOccurrences_mem_NP :
    exactCoverBy3SetsThreeOccurrencesDec ∈ Cslib.Complexity.NP := by
  have cC := polyCanonical_list (polyCanonical_list polyCanonical_nat)
  have dC := polyDecodable_list (polyDecodable_list polyDecodable_nat)
  refine mem_NP_of_polyRaw (polyCanonical_prod polyCanonical_nat cC)
    (polyDecodable_prod polyDecodable_nat dC) cC dC
    (P := fun i => WellFormed i ∧ ExactCoverBy3SetsFeasible i) (fun x => ?_) polyRaw_check
    (fun _ _ => check_sound) Polynomial.X fun i ⟨hw, S, hS, hc⟩ =>
      ⟨S, check_complete hw hS hc, ?_⟩
  · cases h : bitDecode (α := ExactCoverBy3SetsInstance) x <;>
      simp [exactCoverBy3SetsThreeOccurrencesDec, h]
  · have := PolyTimeKit.length_bitEncode_sublist hS
    rw [Polynomial.eval_X, PolyTimeKit.length_bitEncode_prod]
    omega

end MetaMathlibExt.Complexity.NPComplete.ExactCoverBy3SetsThreeOccurrences

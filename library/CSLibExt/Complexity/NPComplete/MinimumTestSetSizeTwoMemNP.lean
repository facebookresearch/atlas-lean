/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.MinimumTestSetSizeTwoDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# MINIMUM TEST SET with tests of size at most 2 belongs to NP

A certificate for an instance `(n, C, K)` is a list `T` of tests. The test `check` asks that the
instance is well formed, that every entry of `T` is a test of `C`, that `T` has at most `K`
entries, that `n ≤ 2 |T| + 1`, and that for all distinct `a, b < n` some entry of `T` contains
exactly one of them (`check_iff`).

* Soundness: the tests of `C` that occur in a passing certificate `T` form a sublist of `C` of at
  most `|T| ≤ K` tests, since `C` has no repeated test, and it separates the same pairs as `T`.
* Completeness: for a yes-instance, a sublist `T` of `C` of at most `K` tests that separates every
  pair passes the check. Its tests have at most two elements and all elements but at most one lie
  in one of them, so `n ≤ 2 |T| + 1` (`le_of_separating`). As a sublist of `C`, this `T` has an
  encoding no longer than that of the instance.
* `minimumTestSetSizeTwo_mem_NP`: MINIMUM TEST SET with tests of size at most 2 belongs to NP. The
  bound `n ≤ 2 |T| + 1` lets the check run over all pairs of elements in polynomial time
  (`polyRaw_check`), and `Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw` concludes.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinimumTestSetSizeTwo

open MetaMathlibExt BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MinimumTestSet
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop

/-! ### The check on decoded instances -/

-- The range is taken up to the length of a list because `PolyRaw` has a rule for such ranges.
/-- The numbers below both `n` and `2 |T| + 1`, in increasing order. -/
private def elements (n : ℕ) (T : List (List ℕ)) : List ℕ :=
  (List.range ([] :: (T ++ T)).length).filter fun a => decide (a < n)

/-- The check of a certificate `T` against an instance `(n, C, K)`: every test of `C` is strictly
increasing with entries below `n` and has at most two of them, no test occurs twice, `0 < K ≤ |C|`,
every entry of `T` is a test of `C`, `|T| ≤ K`, `n ≤ 2 |T| + 1`, and for all `a` and `b` in
`elements n T`, `a = b` or some entry of `T` contains exactly one of them. -/
private def check (z : MinimumTestSetInstance × List (List ℕ)) : Bool :=
  z.1.2.1.all (fun t => t.all (fun x => decide (x < z.1.1)) && decide (t.Pairwise (· < ·)) &&
      decide (t.length ≤ 2)) &&
    decide (z.1.2.1.dedup = z.1.2.1) && decide (0 < z.1.2.2) &&
    decide (z.1.2.2 ≤ z.1.2.1.length) && z.2.all (fun t => decide (t ∈ z.1.2.1)) &&
    decide (z.2.length ≤ z.1.2.2) && decide (z.1.1 ≤ 2 * z.2.length + 1) &&
    (elements z.1.1 z.2).all fun a => (elements z.1.1 z.2).all fun b =>
      decide (a = b) || z.2.any fun s => !decide (decide (a ∈ s) = decide (b ∈ s))

/-- A certificate `T` passes the check for `(n, C, K)` exactly when the instance is well formed,
every entry of `T` is a test of `C`, `|T| ≤ K`, `n ≤ 2 |T| + 1`, and for all distinct `a, b < n`
some entry of `T` contains exactly one of them. -/
private theorem check_iff {n K : ℕ} {C T : List (List ℕ)} :
    check ((n, C, K), T) = true ↔ WellFormed (n, C, K) ∧ (∀ t ∈ T, t ∈ C) ∧ T.length ≤ K ∧
      n ≤ 2 * T.length + 1 ∧
      ∀ a < n, ∀ b < n, a ≠ b → ∃ s ∈ T, (a ∈ s ∧ b ∉ s) ∨ (a ∉ s ∧ b ∈ s) := by
  have hmem (hn : n ≤ 2 * T.length + 1) (a : ℕ) : a ∈ elements n T ↔ a < n := by
    simp [elements]; omega
  have hsep (a b : ℕ) (s : List ℕ) :
      ((a ∈ s ∧ b ∉ s) ∨ (a ∉ s ∧ b ∈ s)) ↔ ¬(a ∈ s ↔ b ∈ s) := by tauto
  simp only [check, WellFormed, MinimumTestSet.WellFormed, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq, List.dedup_eq_self, Bool.or_eq_true, List.any_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_decide, hsep]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨hC, hnd⟩, hK⟩, hKC⟩, hTC⟩, hTK⟩, hn⟩, h⟩
    simp only [hmem hn] at h
    exact ⟨⟨fun s hs => ⟨(hC s hs).1.2.imp ne_of_lt, (hC s hs).1.1⟩,
      fun s hs => ⟨(hC s hs).1.2, (hC s hs).2⟩, hnd, hK, hKC⟩, hTC, hTK, hn,
      fun a ha b hb hab => (h a ha b hb).resolve_left hab⟩
  · rintro ⟨⟨hC, hC', hnd, hK, hKC⟩, hTC, hTK, hn, h⟩
    simp only [hmem hn]
    exact ⟨⟨⟨⟨⟨⟨⟨fun s hs => ⟨⟨(hC s hs).2, (hC' s hs).1⟩, (hC' s hs).2⟩, hnd⟩, hK⟩, hKC⟩, hTC⟩,
      hTK⟩, hn⟩, fun a ha b hb => or_iff_not_imp_left.mpr (h a ha b hb)⟩

/-- If a map to lists of natural numbers is raw polynomial-time, then so is the test that its value
is strictly increasing. -/
private theorem polyRaw_increasing {α : Type} [BitstringEncoding α] {l : α → List ℕ}
    (hl : PolyRaw l) : PolyRaw fun a => decide ((l a).Pairwise (· < ·)) :=
  (PolyRaw.listPairwise (R := fun _ x y => decide (x < y)) hl (by fun_prop)).congr fun a => by simp

attribute [local fun_prop] PolyRaw.le polyRaw_increasing in
private theorem polyRaw_check : PolyRaw check := by
  unfold check elements
  fun_prop

/-! ### Membership in NP -/

/-- A list of tests separating every pair of distinct elements below `n`, each test of at most two
elements, covers all of them but at most one, so `n` is at most twice the number of tests plus
one. -/
private theorem le_of_separating {n : ℕ} {T : List (List ℕ)} (hT : ∀ s ∈ T, s.length ≤ 2)
    (hsep : ∀ a < n, ∀ b < n, a ≠ b → ∃ s ∈ T, (a ∈ s ∧ b ∉ s) ∨ (a ∉ s ∧ b ∈ s)) :
    n ≤ 2 * T.length + 1 := by
  have hout : (Finset.range n \ T.flatten.toFinset).card ≤ 1 :=
    Finset.card_le_one.mpr fun a ha b hb => by
      simp only [Finset.mem_sdiff, Finset.mem_range, List.mem_toFinset, List.mem_flatten] at ha hb
      by_contra hab
      obtain ⟨s, hs, ⟨h, -⟩ | ⟨-, h⟩⟩ := hsep a ha.1 b hb.1 hab
      exacts [ha.2 ⟨s, hs, h⟩, hb.2 ⟨s, hs, h⟩]
  have hle := List.sum_le_length_nsmul (T.map List.length) 2 (by simpa using hT)
  have hsd := Finset.card_le_card_sdiff_add_card (s := Finset.range n) (t := T.flatten.toFinset)
  have hcard := List.toFinset_card_le T.flatten
  rw [List.length_flatten] at hcard
  simp only [List.length_map, smul_eq_mul, Finset.card_range] at hle hsd
  omega

/-- **MINIMUM TEST SET with tests of size at most 2 belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem minimumTestSetSizeTwo_mem_NP :
    minimumTestSetSizeTwoDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have cT := polyCanonical_list (polyCanonical_list cn)
  have dT := polyDecodable_list (polyDecodable_list dn)
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ MinimumTestSetFeasible i)
    (polyCanonical_prod cn (polyCanonical_prod cT cn))
    (polyDecodable_prod dn (polyDecodable_prod dT dn)) cT dT (fun x => ?_) polyRaw_check ?_
    Polynomial.X ?_
  · unfold minimumTestSetSizeTwoDec
    cases bitDecode (α := MinimumTestSetInstance) x <;> simp
  · rintro ⟨n, C, K⟩ T h
    obtain ⟨hw, hTC, hTK, -, hsep⟩ := check_iff.mp h
    refine ⟨hw, C.filter (· ∈ T), List.filter_sublist, ?_, fun a ha b hb hab => ?_⟩
    · have hsub : C.filter (· ∈ T) ⊆ T := fun t ht => by simpa using (List.mem_filter.mp ht).2
      exact ((hw.2.2.1.filter _).subperm hsub).length_le.trans hTK
    · obtain ⟨s, hs, h⟩ := hsep a ha b hb hab
      exact ⟨s, List.mem_filter.mpr ⟨hTC s hs, by simpa using hs⟩, h⟩
  · rintro ⟨n, C, K⟩ ⟨hw, T, hT, hTK, hsep⟩
    refine ⟨T, check_iff.mpr ⟨hw, fun t ht => hT.subset ht, hTK,
      le_of_separating (fun s hs => (hw.2.1 s (hT.subset hs)).2) hsep, hsep⟩, ?_⟩
    have := Cslib.Complexity.PolyTimeKit.length_bitEncode_sublist hT
    simp only [PolyRaw.encode_pair, List.length_append, length_delimit, Polynomial.eval_X]
    dsimp only at this
    omega

end MetaMathlibExt.Complexity.NPComplete.MinimumTestSetSizeTwo

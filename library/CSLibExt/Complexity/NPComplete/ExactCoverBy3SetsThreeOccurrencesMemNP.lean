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
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Input.ClosestNormalize
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Combinatorics.InfiniteWord.GeneralizedThueMorseSequence

/-!
# EXACT COVER BY 3-SETS with at most three occurrences per element belongs to NP

A certificate for an instance `(q, C)` is a pair `(t, S)` of a number and a list of lists of
numbers, meant to be `3q` and the members of an exact cover. The check `check (q, C) (t, S)` asks
that `q + q + q = t`; that every member of `C` lists three numbers in increasing order, each
below `t`; that no member of `C` is listed twice; that no number is listed more than three times
in the members of `C` together; that every member of `S` is a member of `C`; that no number is
listed twice in the members of `S` together; and that `S` has `q` members.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance with an
  exact cover (the members of `C` that are members of `S`), and a well-formed instance `(q, C)`
  with an exact cover `C'` passes the certificate `(3q, C')`. For every sublist `C'` of `C`, this
  certificate has at most `4 (|x| + 1)` bits when the bit string `x` decodes as `(q, C)`
  (`length_certificate_le`).
* `checkRaw`: the check, read on the raw input with the loops over frames of
  `Cslib.Complexity.PolynomialEncoding.FrameLoop`, the frame-multiplicity check
  `Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck` on lists whose numbers are
  normalized with `Cslib.Complexity.FramedCNF.normalizeNat`, and the SUBSET SUM verifier
  `Cslib.Complexity.Karp.SSVerify.ssCheck` for `q + q + q = t`. `checkRaw_eq` relates it to
  `check` and `polyCheckRaw` shows that it is polynomial-time. The verifier `verify checkRaw`
  accepts when the instance and the certificate decode and `checkRaw` passes (`polyVerify`).
* `exactCoverBy3SetsThreeOccurrences_mem_NP`: the problem belongs to NP.

The section on helpers copied from other modules collects the declarations copied or closely
adapted from other modules: the normalizing scan `natStep`, `natFinish`, `scan_nat_aux`,
`scan_nat` and the lemma `unframeBits_frames` of `CSLibExt.Complexity.NPComplete.KAnonymityMemNP`,
the lemma `blocks_of_decode` of `CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop`,
and the verifier `verify`, its decoding lemmas and `polyVerify` of
`CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`. `checkRaw_eq`, `polyCheckRaw` and
the proof of membership follow that module too; the SUBSET SUM test `sumOkRaw` and the
multiplicity lemmas `countCheck_bitEncode` and `countCheck_two` adapt helpers of
`CSLibExt.Complexity.NPComplete.KAnonymityMemNP`, as their docstrings say.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ExactCoverBy3SetsThreeOccurrences

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.ExactCoverBy3Sets
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameMap Cslib.Complexity.PolynomialEncoding.FrameCount
open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode length_normalizeNat_le)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

/-! ### The check on decoded instances -/

/-- The certificate: a number, meant to be `3q`, and the members of an exact cover. -/
private abbrev Certificate := ℕ × List (List ℕ)

/-- A member `s` of `C` lists three numbers in increasing order, each below `t`. -/
private def tripleOk (t : ℕ) (s : List ℕ) : Bool :=
  decide (s.length = 3) && decide (s.getD 0 0 < s.getD 1 0) &&
    decide (s.getD 1 0 < s.getD 2 0) && s.all fun e => decide (e < t)

/-- The check of a certificate `(t, S)` against a decoded instance `(q, C)`. -/
private def check (i : ExactCoverBy3SetsInstance) (c : Certificate) : Bool :=
  i.2.all (tripleOk c.1) && decide (i.1 + i.1 + i.1 = c.1) && decide i.2.Nodup &&
    (i.2.flatten.all fun x => decide (i.2.flatten.count x ≤ 3)) &&
    (c.2.all fun s => i.2.any fun u => decide (s = u)) && decide c.2.flatten.Nodup &&
    decide (c.2.length = i.1)

private theorem tripleOk_iff {t : ℕ} {s : List ℕ} :
    tripleOk t s = true ↔ s.length = 3 ∧ s.Pairwise (· < ·) ∧ ∀ e ∈ s, e < t := by
  simp only [tripleOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨⟨⟨hl, h₀⟩, h₁⟩, ht⟩
    obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.mp hl
    simp only [List.getD_cons_zero, List.getD_cons_succ] at h₀ h₁
    refine ⟨rfl, ?_, ht⟩
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
    omega
  · rintro ⟨hl, hp, ht⟩
    obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.mp hl
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true] at hp
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    exact ⟨⟨⟨rfl, hp.1.1⟩, hp.2⟩, ht⟩

/-- When every member of `C` is duplicate-free, a number is listed in the members of `C`
together as often as members of `C` contain it. -/
private theorem count_flatten_eq {C : List (List ℕ)} (hC : ∀ s ∈ C, s.Nodup) (x : ℕ) :
    C.flatten.count x = (C.filter fun s => x ∈ s).length := by
  induction C with
  | nil => simp
  | cons s C ih =>
    rw [List.flatten_cons, List.count_append,
      ih fun u hu => hC u (List.mem_cons_of_mem _ hu),
      (hC s List.mem_cons_self).count, List.filter_cons]
    by_cases hx : x ∈ s <;> simp [hx, Nat.add_comm]

/-- A duplicate-free list of numbers below `n` has `n` entries exactly when it lists every
number below `n`. -/
private theorem length_eq_iff_of_nodup {l : List ℕ} {n : ℕ} (hl : l.Nodup)
    (hb : ∀ x ∈ l, x < n) : l.length = n ↔ ∀ x < n, x ∈ l := by
  have hsub : l.toFinset ⊆ Finset.range n := fun x hx =>
    Finset.mem_range.mpr (hb x (List.mem_toFinset.mp hx))
  have hcard : l.toFinset.card = l.length := List.toFinset_card_of_nodup hl
  constructor
  · intro hlen x hx
    have heq : l.toFinset = Finset.range n :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcard, hlen, Finset.card_range])
    exact List.mem_toFinset.mp (heq ▸ Finset.mem_range.mpr hx)
  · intro hall
    have heq : l.toFinset = Finset.range n := Finset.Subset.antisymm hsub fun x hx =>
      List.mem_toFinset.mpr (hall x (Finset.mem_range.mp hx))
    rw [← hcard, heq, Finset.card_range]

/-- **Soundness.** A passing certificate gives a well-formed instance with an exact cover. -/
private theorem check_sound {i : ExactCoverBy3SetsInstance} {c : Certificate}
    (h : check i c = true) : WellFormed i ∧ ExactCoverBy3SetsFeasible i := by
  obtain ⟨q, C⟩ := i
  obtain ⟨t, S⟩ := c
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true]
    at h
  obtain ⟨⟨⟨⟨⟨⟨hC, ht⟩, hnd⟩, hocc⟩, hSC⟩, hSnd⟩, hSl⟩ := h
  have hC' (s : List ℕ) (hs : s ∈ C) :
      s.length = 3 ∧ s.Pairwise (· < ·) ∧ ∀ e ∈ s, e < 3 * q := by
    obtain ⟨hl, hp, hb⟩ := tripleOk_iff.mp (hC s hs)
    exact ⟨hl, hp, fun e he => by have := hb e he; omega⟩
  have hnodup (s : List ℕ) (hs : s ∈ C) : s.Nodup := (hC' s hs).2.1.imp Nat.ne_of_lt
  refine ⟨⟨fun s hs => ⟨(hC' s hs).1, hnodup s hs, (hC' s hs).2.2⟩, fun s hs => (hC' s hs).2.1,
    hnd, fun x _ => ?_⟩, ?_⟩
  · rw [← count_flatten_eq hnodup]
    by_cases hmem : x ∈ C.flatten
    · exact hocc x hmem
    · rw [List.count_eq_zero_of_not_mem hmem]
      omega
  · have hSC' (s : List ℕ) (hs : s ∈ S) : s ∈ C := by
      obtain ⟨u, hu, rfl⟩ := hSC s hs
      exact hu
    have hbound (x : ℕ) (hx : x ∈ S.flatten) : x < 3 * q := by
      obtain ⟨s, hs, hxs⟩ := List.mem_flatten.mp hx
      exact (hC' s (hSC' s hs)).2.2 x hxs
    have hlen : S.flatten.length = 3 * q := by
      have := GeneralizedThueMorse.length_flatten_eq S 3 fun s hs => (hC' s (hSC' s hs)).1
      omega
    have hcover := (length_eq_iff_of_nodup hSnd hbound).mp hlen
    have hdisj := (List.nodup_flatten.mp hSnd).2
    have : Std.Symm (List.Disjoint (α := ℕ)) := ⟨fun _ _ h => h.symm⟩
    refine ⟨C.filter fun s => decide (s ∈ S), List.filter_sublist, fun x hx => ?_⟩
    obtain ⟨s, hs, hxs⟩ := List.mem_flatten.mp (hcover x hx)
    refine ⟨s, ⟨List.mem_filter.mpr ⟨hSC' s hs, decide_eq_true hs⟩, hxs⟩, ?_⟩
    rintro u ⟨hu, hxu⟩
    have huS : u ∈ S := of_decide_eq_true (List.mem_filter.mp hu).2
    by_contra hne
    exact hdisj.forall huS hs hne hxu hxs

/-- **Completeness.** A well-formed instance `(q, C)` with an exact cover `C'` passes the
certificate `(3q, C')`. -/
private theorem check_complete {i : ExactCoverBy3SetsInstance} (hw : WellFormed i)
    {sub : List (List ℕ)} (hsub : sub.Sublist i.2) (hcov : ∀ x < 3 * i.1, ∃! s ∈ sub, x ∈ s) :
    check i (3 * i.1, sub) = true := by
  obtain ⟨q, C⟩ := i
  obtain ⟨hwf, hinc, hnd, hocc⟩ := hw
  dsimp only at hsub hcov hwf hinc hnd hocc ⊢
  have hsubC (s : List ℕ) (hs : s ∈ sub) : s ∈ C := hsub.subset hs
  have hdisj : sub.Pairwise List.Disjoint := (hnd.sublist hsub).pairwise_of_forall_ne
    fun a ha b hb hab x hxa hxb => by
      obtain ⟨s, -, huniq⟩ := hcov x ((hwf a (hsubC a ha)).2.2 x hxa)
      exact hab ((huniq a ⟨ha, hxa⟩).trans (huniq b ⟨hb, hxb⟩).symm)
  have hflat : sub.flatten.Nodup :=
    List.nodup_flatten.mpr ⟨fun s hs => (hwf s (hsubC s hs)).2.1, hdisj⟩
  have hbound (x : ℕ) (hx : x ∈ sub.flatten) : x < 3 * q := by
    obtain ⟨s, hs, hxs⟩ := List.mem_flatten.mp hx
    exact (hwf s (hsubC s hs)).2.2 x hxs
  have hlen := (length_eq_iff_of_nodup hflat hbound).mpr fun x hx => by
    obtain ⟨s, ⟨hs, hxs⟩, -⟩ := hcov x hx
    exact List.mem_flatten.mpr ⟨s, hs, hxs⟩
  rw [GeneralizedThueMorse.length_flatten_eq sub 3 fun s hs => (hwf s (hsubC s hs)).1] at hlen
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true]
  refine ⟨⟨⟨⟨⟨⟨fun s hs => tripleOk_iff.mpr ⟨(hwf s hs).1, hinc s hs, (hwf s hs).2.2⟩,
    by omega⟩, hnd⟩, fun x hx => ?_⟩, fun s hs => ⟨s, hsubC s hs, rfl⟩⟩, hflat⟩, by omega⟩
  obtain ⟨s, hs, hxs⟩ := List.mem_flatten.mp hx
  rw [count_flatten_eq fun s hs => (hwf s hs).2.1]
  exact hocc x ((hwf s hs).2.2 x hxs)

/-! ### Helpers copied from other modules

Each declaration of this section is a copy, or a close adaptation, of a private declaration of
another module, which its docstring names. -/


/-- One step of the scan that normalizes a binary payload; the state is the last bit read.
Copy of the private `natStep` of `KAnonymityMemNP.lean`. -/
private def natStep (_ : Option Bool) (b : Bool) : Option Bool × List Bool := (some b, [b])

/-- The end of the scan that normalizes a binary payload: a payload ending in `false` gets a
final `true`. Copy of the private `natFinish` of `KAnonymityMemNP.lean`. -/
private def natFinish (q : Option Bool) : List Bool := if q = some false then [true] else []

/-- Copy of the private lemma `scan_nat_aux` of `KAnonymityMemNP.lean`. -/
private theorem scan_nat_aux (p : List Bool) (q : Option Bool) :
    scan natStep natFinish q p = p ++ natFinish (p.getLast?.or q) := by
  induction p generalizing q with
  | nil => rfl
  | cons b p ih =>
    simp only [scan, natStep, ih, List.cons_append]
    cases p <;> simp [List.getLast?_cons]

/-- Copy of the private lemma `scan_nat` of `KAnonymityMemNP.lean`. -/
private theorem scan_nat (p : List Bool) : scan natStep natFinish none p = normalizeNat p := by
  rw [scan_nat_aux, normalizeNat]
  cases h : p.getLast? with
  | none => simp [natFinish]
  | some b => cases b <;> simp [natFinish]

/-- Copy of the private lemma `unframeBits_frames` of `KAnonymityMemNP.lean`. -/
private theorem unframeBits_frames (zs : List (List Bool)) :
    unframeBits (zs.map delimit).flatten = zs.flatten := by
  induction zs with
  | nil => simp [unframeBits]
  | cons z zs ih =>
    simp only [List.map_cons, List.flatten_cons]
    unfold unframeBits at ih ⊢
    rw [blocks_frame, ih]
    simp

/-- A raw list that decodes as a list is a sequence of frames whose payloads decode as its
entries. Copy of the private lemma `blocks_of_decode` of `FrameLoop.lean`. -/
private theorem blocks_of_decode {α : Type} [BitstringEncoding α] {x : List Bool}
    {as : List α} (h : bitDecode (α := List α) x = some as) :
    ∃ bs, undelimitBlocks x = some bs ∧
      List.Forall₂ (fun b a => bitDecode (α := α) b = some a) bs as := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some as at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨bs, hb, List.mapM_eq_some_iff_forall₂.mp hm⟩


/-- **The verifier** for a raw check `R`: the instance and the certificate decode, and `R`
accepts them. Adapted from `verify` of `ConjunctiveBooleanQueryMemNP.lean`. -/
private def verify (R : List Bool → List Bool → Bool) (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := ExactCoverBy3SetsInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && R q.1 q.2

/-- Adapted from `verify_of_decode` of `ConjunctiveBooleanQueryMemNP.lean`. -/
private theorem verify_of_decode (R : List Bool → List Bool → Bool) {x w : List Bool}
    {i : ExactCoverBy3SetsInstance} {c : Certificate} (hx : bitDecode x = some i)
    (hw : bitDecode w = some c) : verify R (x, w) = R x w := by
  simp [verify, hx, hw]

/-- Adapted from `verify_of_decode_none_left` of `ConjunctiveBooleanQueryMemNP.lean`. -/
private theorem verify_of_decode_none_left (R : List Bool → List Bool → Bool) {x : List Bool}
    (hx : bitDecode (α := ExactCoverBy3SetsInstance) x = none) (w : List Bool) :
    verify R (x, w) = false := by
  simp [verify, hx]

/-- Adapted from `verify_of_decode_none_right` of `ConjunctiveBooleanQueryMemNP.lean`. -/
private theorem verify_of_decode_none_right (R : List Bool → List Bool → Bool) {w : List Bool}
    (hw : bitDecode (α := Certificate) w = none) (x : List Bool) : verify R (x, w) = false := by
  simp [verify, hw]

/-- The verifier is polynomial-time when the raw check is polynomial-time on polynomial-time
arguments. Adapted from `polyVerify` of `ConjunctiveBooleanQueryMemNP.lean`. -/
private theorem polyVerify {R : List Bool → List Bool → Bool}
    (hR : ∀ {X W : List Bool → List Bool}, IsPolyTime X → IsPolyTime W →
      IsPolyTime fun s => R (X s) (W s)) : IsPolyTime (verify R) := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable ExactCoverBy3SetsInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_list (polyDecodable_list
      polyDecodable_nat))
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hinst _ hW)) (hR hX hW)
  refine polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]


/-! ### The check on raw bit strings -/

/-- The members of a raw list of members, each with its numbers normalized
(`canonTriples_eq`). -/
private def canonTriples : List Bool → List Bool :=
  frameMap (frameStep natStep natFinish none) (fun _ => []) (false, none)

/-- The numbers of all members of a raw list of members, normalized (`canonEntries_eq`). -/
private def canonEntries (r : List Bool) : List Bool := unframeBits (canonTriples r)

/-- A raw member `s` of the instance, read on `delimit T ++ s`: three numbers in increasing
order, each below the number that `T` decodes as. -/
private def tripleOkRaw (T s : List Bool) : Bool :=
  frameCountEq [true, true] s &&
    decide (decodeNat (frameAt [] s) < decodeNat (frameAt [true] s)) &&
    decide (decodeNat (frameAt [true] s) < decodeNat (frameAt [false, true] s)) &&
    allF (fun T e => decide (decodeNat e < decodeNat T)) T s

/-- `q + q + q = t` for the numbers `q` and `t` that the payloads `Q` and `T` decode as, decided
by the SUBSET SUM verifier on the instance `(q, q, q; t)` with the full mask. Adapted from the
private `guard` of `KAnonymityMemNP.lean`. -/
private def sumOkRaw (Q T : List Bool) : Bool :=
  Karp.SSVerify.ssCheck (delimit (normalizeNat T) ++ (delimit (normalizeNat Q) ++
    (delimit (normalizeNat Q) ++ delimit (normalizeNat Q)))) [true, true, true]

/-- Two raw lists `s` and `u` of numbers with the same entries in the same order, read on
`delimit s ++ u`. -/
private def tripleEqRaw (s u : List Bool) : Bool :=
  all2 (fun _ a b => decide (decodeNat a = decodeNat b)) [] s u

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  allF tripleOkRaw (firstFrame w) (afterFrame x) && sumOkRaw (firstFrame x) (firstFrame w) &&
    countCheck false (canonTriples (afterFrame x)) [true, true] &&
    countCheck false (canonEntries (afterFrame x)) [true, true, true, true] &&
    allF (fun C s => anyF tripleEqRaw s C) (afterFrame x) (afterFrame w) &&
    countCheck false (canonEntries (afterFrame w)) [true, true] &&
    frameCountEq (firstFrame x) (afterFrame w)

/-! ### The raw check reads the decoded instance -/

/-- On a raw list `s` that decodes as a list `l` of numbers, the payload of `s` at index
`decodeNat j` decodes as the entry of `l` at that index, and as `0` past the end of `l`. -/
private theorem decodeNat_frameAt {s : List Bool} {l : List ℕ} (hs : bitDecode s = some l)
    (j : List Bool) : decodeNat (frameAt j s) = l.getD (decodeNat j) 0 := by
  rw [decode_list_nat] at hs
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp hs
  simp only [frameAt, hb]
  exact (List.getD_map bs [] decodeNat).symm

private theorem tripleOkRaw_eq (T s : List Bool) {l : List ℕ} (hs : bitDecode s = some l) :
    tripleOkRaw T s = tripleOk (decodeNat T) l := by
  have hall : allF (fun T e => decide (decodeNat e < decodeNat T)) T s =
      l.all fun e => decide (e < decodeNat T) :=
    allF_decode hs fun p n hp => by rw [← (Option.some.inj hp : decodeNat p = n)]
  simp only [tripleOkRaw, tripleOk, frameCountEq_decode hs, hall, decodeNat_frameAt hs]
  rfl

private theorem sumOkRaw_eq (Q T : List Bool) :
    sumOkRaw Q T = decide (decodeNat Q + decodeNat Q + decodeNat Q = decodeNat T) := by
  have he : delimit (normalizeNat T) ++ (delimit (normalizeNat Q) ++
      (delimit (normalizeNat Q) ++ delimit (normalizeNat Q))) =
      Karp.encodeSS [decodeNat Q, decodeNat Q, decodeNat Q] (decodeNat T) := by
    simp [Karp.encodeSS, normalizeNat_eq_encode_decode]
  rw [sumOkRaw, he, Bool.eq_iff_iff, Karp.SSVerify.ssCheck_encode, decide_eq_true_iff]
  simp only [Karp.SSVerify.pick, List.headD_cons, List.tail_cons, ite_true, List.sum_cons,
    List.sum_nil]
  omega

private theorem tripleEqRaw_eq {s u : List Bool} {l m : List ℕ} (hs : bitDecode s = some l)
    (hu : bitDecode u = some m) : tripleEqRaw s u = decide (l = m) := by
  rw [tripleEqRaw, all2_decode (Q := fun a b => decide (a = b)) hs hu fun p r a b hp hr => by
    rw [← (Option.some.inj hp : decodeNat p = a), ← (Option.some.inj hr : decodeNat r = b)]]
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  conv_rhs => rw [← List.forall₂_eq_eq_eq (α := ℕ)]
  rw [List.forall₂_iff_zip]
  exact and_congr_right fun _ => ⟨fun h a b hab => h (a, b) hab, fun h p hp => h hp⟩

/-- Mapping a scan over the frames of a raw list that decodes as `as`, where the scan sends
every payload that decodes as `a` to `g a`, gives the frames of the `g a`. -/
private theorem frameMap_of_decode {α Q : Type} [BitstringEncoding α]
    (step : Q → Bool → Q × List Bool) (finish : Q → List Bool) (q₀ : Q) (g : α → List Bool)
    (hg : ∀ p a, bitDecode (α := α) p = some a → scan step finish q₀ p = g a) {r : List Bool}
    {as : List α} (h : bitDecode (α := List α) r = some as) :
    frameMap step finish q₀ r = ((as.map g).map delimit).flatten := by
  obtain ⟨bs, hb, hf⟩ := blocks_of_decode h
  rw [blocks_decode_sound hb, frameMap_frames]
  clear h hb
  induction hf with
  | nil => rfl
  | cons hba _ ih => simp [hg _ _ hba, ih]


private theorem canonTriples_eq {r : List Bool} {C : List (List ℕ)} (h : bitDecode r = some C) :
    canonTriples r = bitEncode C := by
  have hnat (p : List Bool) (n : ℕ) (hn : bitDecode (α := ℕ) p = some n) :
      scan natStep natFinish none p = bitEncode n := by
    rw [scan_nat, normalizeNat_eq_encode_decode, (Option.some.inj hn : decodeNat p = n)]
    rfl
  have htri (p : List Bool) (t : List ℕ) (ht : bitDecode (α := List ℕ) p = some t) :
      scan (frameStep natStep natFinish none) (fun _ => []) (false, none) p = bitEncode t :=
    frameMap_of_decode natStep natFinish none bitEncode hnat ht
  exact frameMap_of_decode _ _ _ bitEncode htri h

private theorem flatten_map_bitEncode (C : List (List ℕ)) :
    (C.map bitEncode).flatten = bitEncode C.flatten := by
  induction C with
  | nil => rfl
  | cons s C ih =>
    rw [List.map_cons, List.flatten_cons, ih, List.flatten_cons]
    change ((s.map bitEncode).map delimit).flatten ++
      ((C.flatten.map bitEncode).map delimit).flatten =
        (((s ++ C.flatten).map bitEncode).map delimit).flatten
    simp

private theorem canonEntries_eq {r : List Bool} {C : List (List ℕ)} (h : bitDecode r = some C) :
    canonEntries r = bitEncode C.flatten := by
  rw [canonEntries, canonTriples_eq h, ← flatten_map_bitEncode]
  exact unframeBits_frames _

/-- The frame-multiplicity check on the encoding of a list compares the multiplicities of its
entries. Adapted from the private `countCheck_frames` and `canon_iff` of
`KAnonymityMemNP.lean`. -/
private theorem countCheck_bitEncode {α : Type} [BitstringEncoding α] [DecidableEq α]
    (dir : Bool) (L : List α) (u : List Bool) :
    countCheck dir (bitEncode L) u = L.all fun a => decide (u.length ≤ L.count a) == dir := by
  change countCheck dir ((L.map bitEncode).map delimit).flatten u = _
  have hinj : Function.Injective (bitEncode (α := α)) :=
    (BitstringEncoding.toEncoding (α := α)).encode_injective
  simp only [countCheck, undelimitBlocks_flatten_delimit, List.all_map, Function.comp_def,
    List.count_map_of_injective _ _ hinj]

/-- No entry of a list occurs twice exactly when the list is duplicate-free. Adapted from the
private `canon_iff` of `KAnonymityMemNP.lean`. -/
private theorem countCheck_two {α : Type} [BitstringEncoding α] [DecidableEq α] (L : List α) :
    countCheck false (bitEncode L) [true, true] = decide L.Nodup := by
  rw [countCheck_bitEncode, Bool.eq_iff_iff, decide_eq_true_iff, List.nodup_iff_count_le_one]
  simp only [List.all_eq_true, beq_iff_eq, decide_eq_false_iff_not, List.length_cons,
    List.length_nil, not_le]
  constructor
  · intro h a
    by_cases ha : a ∈ L
    · have := h a ha
      omega
    · rw [List.count_eq_zero_of_not_mem ha]
      omega
  · intro h a _
    have := h a
    omega

private theorem countCheck_four (L : List ℕ) :
    countCheck false (bitEncode L) [true, true, true, true] =
      L.all fun x => decide (L.count x ≤ 3) := by
  rw [countCheck_bitEncode]
  congr 1
  funext x
  simp only [List.length_cons, List.length_nil]
  by_cases h : L.count x ≤ 3
  · simp [h, show ¬ 0 + 1 + 1 + 1 + 1 ≤ L.count x by omega]
  · simp [h, show 0 + 1 + 1 + 1 + 1 ≤ L.count x by omega]

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : ExactCoverBy3SetsInstance} {c : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) : checkRaw x w = check i c := by
  obtain ⟨q, C⟩ := i
  obtain ⟨t, S⟩ := c
  obtain ⟨hQ, hC⟩ := decode_pair_fields hx
  obtain ⟨hT, hS⟩ := decode_pair_fields hw
  have eq : decodeNat (firstFrame x) = q := Option.some.inj hQ
  have et : decodeNat (firstFrame w) = t := Option.some.inj hT
  simp only [checkRaw, check]
  rw [allF_decode hC fun s l hs => tripleOkRaw_eq _ s hs, sumOkRaw_eq, canonTriples_eq hC,
    canonEntries_eq hC, canonEntries_eq hS, countCheck_two, countCheck_four, countCheck_two,
    allF_decode (P := fun C s => anyF tripleEqRaw s C) hS fun s l hs =>
      anyF_decode (P := tripleEqRaw) hC fun u m hu => tripleEqRaw_eq hs hu,
    frameCountEq_decode hS, eq, et]

/-! ### The raw check is polynomial-time -/

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hTrip : IsPolyTime fun s => tripleOkRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (combine Bool.and
      (polyFrameCountEq (polyConst [true, true]) hA)
      (polyNatLt (polyFrameAt (polyConst []) hA) (polyFrameAt (polyConst [true]) hA)))
      (polyNatLt (polyFrameAt (polyConst [true]) hA) (polyFrameAt (polyConst [false, true]) hA)))
      (polyAllF (P := fun T e => decide (decodeNat e < decodeNat T)) (polyNatLt hA hF) hF hA)
  have hEq : IsPolyTime fun s => tripleEqRaw (firstFrame s) (afterFrame s) :=
    polyAll2 (P := fun _ a b => decide (decodeNat a = decodeNat b))
      (polyNatEq (hA.comp hF) (hA.comp hA)) (polyConst []) hF hA
  have hMem : IsPolyTime fun s => anyF tripleEqRaw (afterFrame s) (firstFrame s) :=
    polyAnyF hEq hA hF
  have hN := FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have hSum {f g : List Bool → List Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :
      IsPolyTime fun s => sumOkRaw (f s) (g s) := by
    have hq := (hf.comp hN).comp polyDelimit
    have ht := (hg.comp hN).comp polyDelimit
    exact (polyPair (polyAppend ht (polyAppend hq (polyAppend hq hq)))
      (polyConst [true, true, true])).comp Karp.isPolyTime_ssCheck
  have hCount (dir : Bool) {f g : List Bool → List Bool} (hf : IsPolyTime f)
      (hg : IsPolyTime g) : IsPolyTime fun s => countCheck dir (f s) (g s) :=
    (polyPair hf hg).comp (isPolyTime_countCheck dir)
  have hCanonT : IsPolyTime canonTriples := polyFrameMap _ _ _
  have hCanonE : IsPolyTime canonEntries := hCanonT.comp (polyBlocks _ _ _)
  have hQ := hX.comp hF
  have hC := hX.comp hA
  have hT := hW.comp hF
  have hS := hW.comp hA
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (polyAllF hTrip hT hC) (hSum hQ hT))
      (hCount false (hC.comp hCanonT) (polyConst [true, true])))
      (hCount false (hC.comp hCanonE) (polyConst [true, true, true, true])))
      (polyAllF (P := fun C s => anyF tripleEqRaw s C) hMem hC hS))
      (hCount false (hS.comp hCanonE) (polyConst [true, true])))
    (polyFrameCountEq hQ hS)

/-! ### The certificate is short -/

/-- A sublist has an encoding no longer than the list's. -/
private theorem length_bitEncode_le_of_sublist {α : Type} [BitstringEncoding α] {l₁ l₂ : List α}
    (h : l₁.Sublist l₂) : (bitEncode l₁).length ≤ (bitEncode l₂).length := by
  induction h with
  | slnil => exact le_rfl
  | @cons l₁ l₂ a _ ih =>
    change _ ≤ (delimit (bitEncode a) ++ bitEncode l₂).length
    simp only [List.length_append, length_delimit]
    omega
  | @cons_cons l₁ l₂ a _ ih =>
    change (delimit (bitEncode a) ++ bitEncode l₁).length ≤
      (delimit (bitEncode a) ++ bitEncode l₂).length
    simp only [List.length_append, length_delimit]
    omega

private theorem size_three_mul_le (q : ℕ) : (3 * q).size ≤ q.size + 2 := by
  rw [Nat.size_le, pow_add]
  have := Nat.lt_size_self q
  generalize 2 ^ q.size = P at this ⊢
  omega

/-- **The certificate is short.** For a bit string `x` that decodes as an instance `(q, C)` and
a sublist `C'` of `C`, the certificate `(3q, C')` has at most `4 (|x| + 1)` bits. -/
private theorem length_certificate_le {x : List Bool} {i : ExactCoverBy3SetsInstance}
    (hx : bitDecode x = some i) {sub : List (List ℕ)} (hsub : sub.Sublist i.2) :
    (bitEncode ((3 * i.1, sub) : Certificate)).length ≤ 4 * (x.length + 1) := by
  obtain ⟨q, C⟩ := i
  obtain ⟨Qp, Cp, rfl, hQ, hC⟩ := decoded_pair_parts hx
  have eq : decodeNat Qp = q := Option.some.inj hQ
  have h₁ := length_bitEncode_le_of_sublist hsub
  have h₂ := ClosestNormalize.rows_encode_length_le hC
  have h₃ := size_three_mul_le q
  have h₄ : q.size ≤ Qp.length + 1 := by
    rw [← eq, ← BinaryNatEncoding.length_encodeNat, ← normalizeNat_eq_encode_decode]
    exact length_normalizeNat_le Qp
  change (delimit (bitEncode (3 * q)) ++ bitEncode sub).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode] at h₁ h₂ ⊢
  omega

/-- **EXACT COVER BY 3-SETS with at most three occurrences per element belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem exactCoverBy3SetsThreeOccurrences_mem_NP :
    exactCoverBy3SetsThreeOccurrencesDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 4 * (Polynomial.X + 1), verify checkRaw,
    polyVerify fun hX hW => polyCheckRaw hX hW, fun x => ?_⟩
  cases hx : bitDecode (α := ExactCoverBy3SetsInstance) x with
  | none =>
    simp [exactCoverBy3SetsThreeOccurrencesDec, hx, verify_of_decode_none_left checkRaw hx]
  | some i =>
    simp only [exactCoverBy3SetsThreeOccurrencesDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, sub, hsub, hcov⟩
      refine ⟨bitEncode ((3 * i.1, sub) : Certificate), ?_, ?_⟩
      · simpa using length_certificate_le hx hsub
      · rw [verify_of_decode checkRaw hx (bitDecode_bitEncode _),
          checkRaw_eq hx (bitDecode_bitEncode _)]
        exact check_complete hw hsub hcov
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify_of_decode_none_right checkRaw hw] at hv
      | some c =>
        rw [verify_of_decode checkRaw hx hw, checkRaw_eq hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.ExactCoverBy3SetsThreeOccurrences

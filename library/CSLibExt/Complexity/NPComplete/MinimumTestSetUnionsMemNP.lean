/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumTestSetUnionsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Logics.Propositional.CookReckhowProperties

/-!
# MINIMUM TEST SET with unions of tests belongs to NP

A certificate for an instance `(n, C, K)` gives three lists:

* the elements `0, …, n - 1`, in any order: when the instance is feasible, at most one element
  lies in no test of `C` (two such elements would lie in no union of tests), so `n` is at most the
  number of entries of `C` plus one, although `n` is written in binary;
* for each test `s` of `C`, one bit per test `t` of `C`, `true` when `t` lists the same elements
  as `s`;
* for each test of the collection, one bit per test of `C`, `true` for the tests whose union it
  is.

`check` asks that the instance is well formed, that the first list has `n` entries, all below `n`
and without repetitions, so that it lists every element; that every row of bits has at most one
`true` bit and matches its definition, so that the tests are distinct as sets; that there are at
most `K` selections, each with one bit per test; and that every two distinct listed elements are
told apart by some selected union.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance with at most
  `K` unions of sublists of `C` that distinguish every pair, and a well-formed yes-instance passes
  the certificate `certOf` of its collection. The certificate has at most `32 (|x| + 1)²` bits on
  an encoding `x` (`length_certOf_le`).
* `verify`: the check on bit strings, read on the raw input with the loops over frames of
  `Cslib.Complexity.PolynomialEncoding.FrameLoop`. Elements are compared by the values their binary
  payloads decode to. Repetitions are found by `FrameCount.countCheck` after the payloads are made
  canonical, and the `true` bits of a row are counted by a finite-state scan that writes one empty
  frame for each of them. `checkRaw_eq` relates the raw check to `check`, and `polyVerify` says
  that it is polynomial-time.
* `minimumTestSetUnions_mem_NP`: MINIMUM TEST SET with unions of tests belongs to NP.

Copied or adapted code: the section of helpers copied from other modules holds every helper copied
or adapted from another module, each with a note naming its source: the verifier layer `verifyOf`,
`verifyOf_of_decode`, `verifyOf_of_decode_none_left`, `verifyOf_of_decode_none_right` and
`polyVerifyOf`, adapted from `verify`, `verify_of_decode*` and `polyVerify` of
`CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP` and stated for any raw check;
`decodeNat_of_decode` and `size_decodeNat_le`, copies of private lemmas of that module;
`frames_of_decode`, `natStep`, `natFinish`, `scan_nat_aux` and `scan_nat`, adapted from
`CSLibExt.Complexity.NPComplete.KAnonymityMemNP` and the private `blocks_of_decode` of
`CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop`; and `length_encode_list_le`, which
generalizes the proof of `Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le`. The layout
of `check` and `checkRaw` and the proofs of `length_certOf_le` and `minimumTestSetUnions_mem_NP`
follow `ConjunctiveBooleanQueryMemNP`; `keepOf`, `keepOf_sublist` and `exists_mask` follow
`Cslib.Complexity.Karp.SSVerify.pick`, `pick_sublist` and `exists_pick`, which are stated for lists
of numbers.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumTestSetUnions

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.MinimumTestSet (MinimumTestSetInstance)
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan Cslib.Complexity.PolynomialEncoding.FrameMap
open Cslib.Complexity.FramedCNF (normalizeNat)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### Helpers copied from other modules

Each declaration of this section copies or adapts a private declaration of another module, named in
its note; the verifier layer is stated for any types of instances and certificates and any raw
check. -/

-- Adapted from the private `verify` of `ConjunctiveBooleanQueryMemNP`: the instance and the
-- certificate decode, and the raw check `chk` passes.
private def verifyOf (α β : Type) [BitstringEncoding α] [BitstringEncoding β]
    (chk : List Bool → List Bool → Bool) (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := α) q.1).isSome && (bitDecode (α := β) q.2).isSome && chk q.1 q.2

-- Adapted from the private `verify_of_decode` of `ConjunctiveBooleanQueryMemNP`.
private theorem verifyOf_of_decode {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {chk : List Bool → List Bool → Bool} {x w : List Bool} {i : α} {c : β}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    verifyOf α β chk (x, w) = chk x w := by
  simp [verifyOf, hx, hw]

-- Adapted from the private `verify_of_decode_none_left` of `ConjunctiveBooleanQueryMemNP`.
private theorem verifyOf_of_decode_none_left {α β : Type} [BitstringEncoding α]
    [BitstringEncoding β] {chk : List Bool → List Bool → Bool} {x : List Bool}
    (hx : bitDecode (α := α) x = none) (w : List Bool) : verifyOf α β chk (x, w) = false := by
  simp [verifyOf, hx]

-- Adapted from the private `verify_of_decode_none_right` of `ConjunctiveBooleanQueryMemNP`.
private theorem verifyOf_of_decode_none_right {α β : Type} [BitstringEncoding α]
    [BitstringEncoding β] {chk : List Bool → List Bool → Bool} {w : List Bool}
    (hw : bitDecode (α := β) w = none) (x : List Bool) : verifyOf α β chk (x, w) = false := by
  simp [verifyOf, hw]

-- Adapted from the private `polyVerify` of `ConjunctiveBooleanQueryMemNP`.
private theorem polyVerifyOf {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (hα : PolyDecodable α) (hβ : PolyDecodable β) {chk : List Bool → List Bool → Bool}
    (hchk : ∀ {X W : List Bool → List Bool}, IsPolyTime X → IsPolyTime W →
      IsPolyTime fun s => chk (X s) (W s)) :
    IsPolyTime (verifyOf α β chk) := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have h := combine Bool.and (combine Bool.and (hα _ hX) (hβ _ hW)) (hchk hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verifyOf]

-- Copy of the private `decodeNat_eq_of_decode` of `ConjunctiveBooleanQueryMemNP`.
private theorem decodeNat_of_decode {p : List Bool} {n : ℕ} (h : bitDecode (α := ℕ) p = some n) :
    decodeNat p = n :=
  Option.some.inj h

-- Copy of the private `size_decodeNat_le` of `ConjunctiveBooleanQueryMemNP`.
private theorem size_decodeNat_le (p : List Bool) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat,
    ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p

-- A raw list that decodes is the frames of payloads that decode to its elements. Adapted from the
-- private `blocks_of_decode` of `FrameLoop`.
private theorem frames_of_decode {α : Type} [BitstringEncoding α] {r : List Bool} {as : List α}
    (h : bitDecode r = some as) :
    ∃ ps : List (List Bool), r = (ps.map delimit).flatten ∧
      List.Forall₂ (fun p a => bitDecode p = some a) ps as := by
  change (undelimitBlocks r).bind (List.mapM bitDecode) = some as at h
  obtain ⟨ps, hps, hm⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨ps, blocks_decode_sound hps, List.mapM_eq_some_iff_forall₂.mp hm⟩

-- The scan that makes a binary payload canonical: copy it, and end it with `true` if it ends
-- with `false`. Adapted from the private `natStep` and `natFinish` of `KAnonymityMemNP`.
private def natStep : Option Bool → Bool → Option Bool × List Bool := fun _ b => (some b, [b])

private def natFinish : Option Bool → List Bool
  | some false => [true]
  | _ => []

-- Adapted from the private `scan_nat_aux` and `scan_nat` of `KAnonymityMemNP`.
private theorem scan_nat_aux : ∀ (q : Option Bool) (p : List Bool),
    scan natStep natFinish q p = p ++ natFinish (p.getLast?.or q)
  | q, [] => by simp [scan]
  | q, b :: p => by
    rw [scan, natStep]
    simp only [List.cons_append, List.nil_append, scan_nat_aux (some b) p]
    cases p with
    | nil => rfl
    | cons c p =>
      cases h : (c :: p).getLast? with
      | none => simp at h
      | some x => simp [h]

private theorem scan_nat (p : List Bool) : scan natStep natFinish none p = normalizeNat p := by
  rw [scan_nat_aux, normalizeNat]
  cases h : p.getLast? with
  | none => simp [natFinish]
  | some c => cases c <;> simp [natFinish]

-- `PolynomialEncoding.list_nat_encode_length_le` for lists of any type, adapted from its proof.
private theorem length_encode_list_le {α : Type} [BitstringEncoding α] (l : List α) (m : ℕ)
    (h : ∀ a ∈ l, (bitEncode a).length ≤ m) : (bitEncode l).length ≤ l.length * (2 * m + 1) := by
  induction l with
  | nil =>
    simp only [List.length_nil, Nat.zero_mul]
    rfl
  | cons a l ih =>
    have ha := h a List.mem_cons_self
    have hl := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    change (delimit (bitEncode a) ++ bitEncode l).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons, Nat.add_mul]
    omega

/-! ### Masks -/

-- The entries of `as` whose bit in `bs` is `true`.
private def keepOf {α : Type} : List α → List Bool → List α
  | a :: as, b :: bs => if b then a :: keepOf as bs else keepOf as bs
  | _, _ => []

private theorem keepOf_sublist {α : Type} :
    ∀ (as : List α) (bs : List Bool), (keepOf as bs).Sublist as
  | [], _ => by simp [keepOf]
  | _ :: _, [] => by simp [keepOf]
  | a :: as, b :: bs => by
    cases b
    · simpa [keepOf] using (keepOf_sublist as bs).cons a
    · simpa [keepOf] using (keepOf_sublist as bs).cons_cons a

private theorem mem_keepOf_iff {α : Type} {e : α} :
    ∀ {as : List α} {bs : List Bool}, e ∈ keepOf as bs ↔ (e, true) ∈ as.zip bs
  | [], _ => by simp [keepOf]
  | _ :: _, [] => by simp [keepOf]
  | a :: as, b :: bs => by
    rw [List.zip_cons_cons, List.mem_cons, ← mem_keepOf_iff]
    cases b <;> simp [keepOf]

-- Every sublist is selected by a mask with one bit per entry.
private theorem exists_mask {α : Type} {t l : List α} (h : t.Sublist l) :
    ∃ m : List Bool, m.length = l.length ∧ keepOf l m = t := by
  induction h with
  | slnil => exact ⟨[], rfl, rfl⟩
  | cons a _ ih =>
    obtain ⟨m, hm, hk⟩ := ih
    exact ⟨false :: m, by simp [hm], by simp [keepOf, hk]⟩
  | cons_cons a _ ih =>
    obtain ⟨m, hm, hk⟩ := ih
    exact ⟨true :: m, by simp [hm], by simp [keepOf, hk]⟩

-- A list of bits that agrees, pair by pair, with the values of `f` on a list of the same length.
-- The private `map_eq_of_zip` of `ConjunctiveBooleanQueryMemNP` states the same fact.
private theorem eq_map_of_zip {α : Type} (f : α → Bool) {l : List α} {d : List Bool}
    (h : l.length = d.length) (hz : ((l.zip d).all fun p => p.2 == f p.1) = true) :
    d = l.map f := by
  have hf : List.Forall₂ (fun a b => f a = b) l d :=
    List.forall₂_iff_zip.mpr ⟨h, fun hp => by
      have hb := List.all_eq_true.mp hz _ hp
      simp only [beq_iff_eq] at hb
      exact hb.symm⟩
  have hm := (List.forall₂_map_left_iff (R := (· = ·))).mpr hf
  rw [List.forall₂_eq_eq_eq] at hm
  exact hm.symm

/-! ### The check on decoded instances -/

-- A certificate: the elements, for each test the tests with the same elements, and the selection
-- masks of the tests of the collection.
private abbrev Certificate := List ℕ × List (List Bool) × List (List Bool)

-- `t` lists every element of `s`.
private def subB (s t : List ℕ) : Bool := s.all fun x => t.any fun y => decide (y = x)

-- `s` and `t` list the same elements.
private def sameB (s t : List ℕ) : Bool := subB s t && subB t s

-- The row of bits `d` of the test `s` matches its definition and has at most one `true` bit.
private def rowB (C : List (List ℕ)) (s : List ℕ) (d : List Bool) : Bool :=
  (decide (C.length = d.length) && (C.zip d).all fun p => p.2 == sameB s p.1) &&
    !decide (1 < (d.filter fun b => b).length)

-- The element `a` lies in the union of the tests selected by `m`.
private def unionB (C : List (List ℕ)) (a : ℕ) (m : List Bool) : Bool :=
  !(decide (C.length = m.length) &&
    (C.zip m).all fun p => !p.2 || !(p.1.any fun y => decide (y = a)))

-- The check of a certificate against a decoded instance.
private def check (i : MinimumTestSetInstance) (c : Certificate) : Bool :=
  i.2.1.all (fun s => s.all fun v => decide (v < i.1)) && i.2.1.all (fun s => decide s.Nodup) &&
    (decide (i.2.1.length = c.2.1.length) && (i.2.1.zip c.2.1).all fun p => rowB i.2.1 p.1 p.2) &&
    decide (0 < i.2.2) && decide (i.2.2 < i.2.1.length + 1) &&
    decide (c.1.length = i.1) && c.1.all (fun u => decide (u < i.1)) && decide c.1.Nodup &&
    !decide (i.2.2 < c.2.2.length) &&
    c.2.2.all (fun m => decide (i.2.1.length = m.length) && (i.2.1.zip m).all fun _ => true) &&
    c.1.all fun a => c.1.all fun b =>
      decide (a = b) || c.2.2.any fun m => unionB i.2.1 a m != unionB i.2.1 b m

private theorem subB_iff {s t : List ℕ} : subB s t = true ↔ ∀ x ∈ s, x ∈ t := by
  simp [subB]

private theorem sameB_iff {s t : List ℕ} : sameB s t = true ↔ s.toFinset = t.toFinset := by
  rw [sameB, Bool.and_eq_true, subB_iff, subB_iff, Finset.ext_iff]
  simp only [List.mem_toFinset]
  exact ⟨fun h x => ⟨h.1 x, h.2 x⟩, fun h => ⟨fun x => (h x).1, fun x => (h x).2⟩⟩

private theorem unionB_iff {C : List (List ℕ)} {a : ℕ} {m : List Bool}
    (h : C.length = m.length) : unionB C a m = true ↔ ∃ s ∈ keepOf C m, a ∈ s := by
  have hl : decide (C.length = m.length) = true := decide_eq_true h
  rw [unionB, hl, Bool.true_and, Bool.not_eq_true', List.all_eq_false]
  constructor
  · rintro ⟨⟨s, b⟩, hp, hne⟩
    cases b
    · simp at hne
    · exact ⟨s, mem_keepOf_iff.mpr hp, by simpa using hne⟩
  · rintro ⟨s, hs, ha⟩
    exact ⟨(s, true), mem_keepOf_iff.mp hs, by simpa using ha⟩

-- The number of `true` bits of the values of `f` on `l`.
private theorem length_filter_map {α : Type} (f : α → Bool) (l : List α) :
    ((l.map f).filter fun b => b).length = l.countP f := by
  rw [List.filter_map, List.length_map, List.countP_eq_length_filter]
  rfl

-- The number of tests with the same elements as `s` is the number of copies of its set.
private theorem countP_sameB {C : List (List ℕ)} (s : List ℕ) :
    C.countP (sameB s) = (C.map List.toFinset).count s.toFinset := by
  rw [List.count_eq_countP, List.countP_map]
  refine List.countP_congr fun t _ => ?_
  rw [sameB_iff]
  simp only [Function.comp_apply, beq_iff_eq]
  exact eq_comm

-- A list of `n` numbers below `n` without repetitions contains every number below `n`.
private theorem mem_of_nodup {U : List ℕ} {n : ℕ} (hlen : U.length = n) (hlt : ∀ u ∈ U, u < n)
    (hnd : U.Nodup) {a : ℕ} (ha : a < n) : a ∈ U := by
  have hsub : U ⊆ List.range n := fun u hu => List.mem_range.mpr (hlt u hu)
  have hperm := (hnd.subperm hsub).perm_of_length_le (by simp [hlen])
  exact hperm.mem_iff.mpr (List.mem_range.mpr ha)

-- A passing certificate gives a well-formed instance with at most `K` unions of sublists of `C`
-- that distinguish every pair.
private theorem check_sound {i : MinimumTestSetInstance} {c : Certificate}
    (h : check i c = true) : WellFormed i ∧ MinimumTestSetUnionsFeasible i := by
  obtain ⟨n, C, K⟩ := i
  obtain ⟨U, D, T⟩ := c
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt, List.all_eq_true, Bool.or_eq_true, List.any_eq_true,
    bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hent, hnd⟩, hDlen, hrows⟩, hK0⟩, hKC⟩, hUlen⟩, hU⟩, hUnd⟩, hTK⟩, hTlen⟩,
    hsep⟩ := h
  have hnd' : ∀ s ∈ C, s.Nodup := fun s hs => by simpa using hnd s hs
  have hUnd' : U.Nodup := by simpa using hUnd
  refine ⟨⟨fun s hs => ⟨hnd' s hs, fun v hv => hent s hs v hv⟩, ?_, hK0,
    Nat.lt_succ_iff.mp hKC⟩, ?_⟩
  · rw [List.nodup_iff_count_le_one]
    intro F
    by_cases hF : F ∈ C.map List.toFinset
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hF
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hs
      have hpair : (C[k], D[k]'(hDlen ▸ hk)) ∈ C.zip D := by
        rw [List.mem_iff_getElem]
        exact ⟨k, by simp [hk, ← hDlen], by simp⟩
      have hrow := hrows _ hpair
      simp only [rowB, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
        decide_eq_false_iff_not, not_lt] at hrow
      obtain ⟨⟨hlen, hz⟩, hcount⟩ := hrow
      rw [eq_map_of_zip _ hlen hz, length_filter_map] at hcount
      rw [← countP_sameB]
      exact hcount
    · rw [List.count_eq_zero_of_not_mem hF]
      exact Nat.zero_le _
  · refine ⟨T.map (keepOf C), fun t ht => ?_, by simpa using hTK, fun a ha b hb hab => ?_⟩
    · obtain ⟨m, -, rfl⟩ := List.mem_map.mp ht
      exact keepOf_sublist C m
    · rcases hsep a (mem_of_nodup hUlen hU hUnd' ha) b (mem_of_nodup hUlen hU hUnd' hb) with
        h | ⟨m, hm, hne⟩
      · exact absurd h hab
      · refine ⟨keepOf C m, List.mem_map_of_mem hm, ?_⟩
        have hlen := (hTlen m hm).1
        have ha' := unionB_iff (a := a) hlen
        have hb' := unionB_iff (a := b) hlen
        cases hua : unionB C a m <;> cases hub : unionB C b m <;> simp_all

-- The mask of a sublist of `C`, and the empty list for anything else.
private noncomputable def maskOf (C t : List (List ℕ)) : List Bool :=
  open Classical in if h : t.Sublist C then Classical.choose (exists_mask h) else []

private theorem maskOf_spec {C t : List (List ℕ)} (h : t.Sublist C) :
    (maskOf C t).length = C.length ∧ keepOf C (maskOf C t) = t := by
  simp only [maskOf, h, ↓reduceDIte]
  exact Classical.choose_spec (exists_mask h)

-- The certificate of a collection `T` of unions of sublists of `C`.
private noncomputable def certOf (n : ℕ) (C : List (List ℕ)) (T : List (List (List ℕ))) :
    Certificate :=
  (List.range n, C.map (fun s => C.map (sameB s)), T.map (maskOf C))

-- A well-formed yes-instance passes the certificate of its collection.
private theorem check_complete {i : MinimumTestSetInstance} (hw : WellFormed i)
    {T : List (List (List ℕ))} (hT : ∀ t ∈ T, t.Sublist i.2.1) (hTK : T.length ≤ i.2.2)
    (hsep : ∀ a < i.1, ∀ b < i.1, a ≠ b →
      ∃ t ∈ T, ((∃ s ∈ t, a ∈ s) ∧ ¬ ∃ s ∈ t, b ∈ s) ∨ (¬ (∃ s ∈ t, a ∈ s) ∧ ∃ s ∈ t, b ∈ s)) :
    check i (certOf i.1 i.2.1 T) = true := by
  obtain ⟨n, C, K⟩ := i
  obtain ⟨hwf, hdist, hK0, hKC⟩ := hw
  dsimp only at hT hTK hsep hwf hdist hK0 hKC
  have hunion : ∀ t ∈ T, ∀ x, unionB C x (maskOf C t) = true ↔ ∃ s ∈ t, x ∈ s := by
    intro t ht x
    obtain ⟨hlen, hkeep⟩ := maskOf_spec (hT t ht)
    rw [unionB_iff hlen.symm, hkeep]
  simp only [check, certOf, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt, List.all_eq_true, Bool.or_eq_true, List.any_eq_true,
    bne_iff_ne, ne_eq, List.length_map, List.length_range, List.mem_range, List.mem_map]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨fun s hs v hv => (hwf s hs).2 v hv, fun s hs => by simpa using (hwf s hs).1⟩,
    trivial, fun p hp => ?_⟩, hK0⟩, by omega⟩, trivial⟩, fun u hu => hu⟩,
    decide_eq_true List.nodup_range⟩, hTK⟩, ?_⟩, fun a ha b hb => ?_⟩
  · rw [← List.map_prod_left_eq_zip, List.mem_map] at hp
    obtain ⟨s, hs, rfl⟩ := hp
    simp only [rowB, List.length_map, decide_true, Bool.true_and, Bool.and_eq_true,
      List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
    refine ⟨fun p hp => ?_, ?_⟩
    · rw [← List.map_prod_left_eq_zip, List.mem_map] at hp
      obtain ⟨t, -, rfl⟩ := hp
      simp
    · rw [length_filter_map, countP_sameB]
      exact List.nodup_iff_count_le_one.mp hdist _
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨(maskOf_spec (hT t ht)).1.symm, fun _ _ => trivial⟩
  · by_cases hab : a = b
    · exact Or.inl hab
    · right
      obtain ⟨t, ht, hx⟩ := hsep a ha b hb hab
      refine ⟨_, ⟨t, ht, rfl⟩, fun heq => ?_⟩
      have ha' := hunion t ht a
      have hb' := hunion t ht b
      rcases hx with ⟨hax, hbx⟩ | ⟨hax, hbx⟩
      · exact hbx (hb'.mp (heq ▸ ha'.mpr hax))
      · exact hax (ha'.mp (heq.symm ▸ hb'.mpr hbx))

/-! ### The check on raw bit strings -/

-- A number `v` below `N`, read on `delimit N ++ v`.
private def ltRaw (N v : List Bool) : Bool := decide (decodeNat v < decodeNat N)

-- A test `s` whose entries are below `N`, read on `delimit N ++ s`.
private def entriesRaw (N s : List Bool) : Bool := allF ltRaw N s

-- A raw list of numbers without repetitions: no canonical payload occurs twice.
private def nodupRaw (s : List Bool) : Bool :=
  FrameCount.countCheck false (frameMap natStep natFinish none s) [true, true]

private def nodupFRaw (_c s : List Bool) : Bool := nodupRaw s

-- A number `y` equal to the number `x`, read on `delimit x ++ y`.
private def eqRaw (x y : List Bool) : Bool := decide (decodeNat y = decodeNat x)

-- The number `x` occurs in the list `t`.
private def memRaw (t x : List Bool) : Bool := anyF eqRaw x t

-- The list `t` contains every entry of `s`, read on `delimit t ++ s`.
private def subRaw (t s : List Bool) : Bool := allF memRaw t s

private def sameRaw (s t : List Bool) : Bool := subRaw t s && subRaw s t

-- The bit `b` of the test `t` in the row of the test `s`, read on
-- `delimit s ++ delimit t ++ b`.
private def bitRaw (s t b : List Bool) : Bool := b.headD false == sameRaw s t

-- One transition of the scan that writes one empty frame for each `true` entry of a raw list of
-- Booleans, whose frames are `true, b, false`.
private def trueStep : Option (Option Bool) → Bool → Option (Option Bool) × List Bool
  | none, _ => (some none, [])
  | some none, b => (some (some b), [])
  | some (some b), _ => (none, if b then [false] else [])

private def trueFrames : List Bool → List Bool := scan trueStep (fun _ => []) none

-- The row `d` of the test `s`, read on `delimit C ++ delimit s ++ d`.
private def rowRaw (C s d : List Bool) : Bool :=
  all2 bitRaw s C d && !frameLt [true] (trueFrames d)

-- The test `s` with its bit `b` does not put `a` in the union, read on
-- `delimit a ++ delimit s ++ b`.
private def notHereRaw (a s b : List Bool) : Bool := !b.headD false || !memRaw s a

private def unionRaw (C a m : List Bool) : Bool := !all2 notHereRaw a C m

-- The mask `m` tells `a` and `b` apart, read on `delimit (delimit C ++ (delimit a ++ b)) ++ m`.
private def sepRaw (c m : List Bool) : Bool :=
  unionRaw (firstFrame c) (firstFrame (afterFrame c)) m !=
    unionRaw (firstFrame c) (afterFrame (afterFrame c)) m

-- The elements `a` and `b` are equal or told apart, read on
-- `delimit (delimit C ++ (delimit T ++ a)) ++ b`.
private def pairRaw (c b : List Bool) : Bool :=
  decide (decodeNat (afterFrame (afterFrame c)) = decodeNat b) ||
    anyF sepRaw (delimit (firstFrame c) ++ (delimit (afterFrame (afterFrame c)) ++ b))
      (firstFrame (afterFrame c))

-- Every element is equal to `a` or told apart from it, read on
-- `delimit (delimit C ++ (delimit T ++ U)) ++ a`.
private def rowPairRaw (c a : List Bool) : Bool :=
  allF pairRaw (delimit (firstFrame c) ++ (delimit (firstFrame (afterFrame c)) ++ a))
    (afterFrame (afterFrame c))

-- The check that always passes, so that `all2 trueRaw` only compares numbers of frames.
private def trueRaw (_c _a _b : List Bool) : Bool := true

-- A mask `m` with one bit per test of `C`, read on `delimit C ++ m`.
private def lenRaw (C m : List Bool) : Bool := all2 trueRaw [] C m

-- The check on a raw instance `x` and a raw certificate `w`.
private def checkRaw (x w : List Bool) : Bool :=
  allF entriesRaw (firstFrame x) (firstFrame (afterFrame x)) &&
    allF nodupFRaw [] (firstFrame (afterFrame x)) &&
    all2 rowRaw (firstFrame (afterFrame x)) (firstFrame (afterFrame x))
      (firstFrame (afterFrame w)) &&
    !(afterFrame (afterFrame x)).isEmpty &&
    frameLt (afterFrame (afterFrame x)) (firstFrame (afterFrame x) ++ delimit []) &&
    frameCountEq (firstFrame x) (firstFrame w) && allF ltRaw (firstFrame x) (firstFrame w) &&
    nodupRaw (firstFrame w) &&
    !frameLt (afterFrame (afterFrame x)) (afterFrame (afterFrame w)) &&
    allF lenRaw (firstFrame (afterFrame x)) (afterFrame (afterFrame w)) &&
    allF rowPairRaw (delimit (firstFrame (afterFrame x)) ++
      (delimit (afterFrame (afterFrame w)) ++ firstFrame w)) (firstFrame w)

-- The verifier: the instance and the certificate decode, and the check passes.
private def verify : List Bool × List Bool → Bool :=
  verifyOf MinimumTestSetInstance Certificate checkRaw

/-! ### The raw check reads the decoded instance -/

private theorem isEmpty_eq (p : List Bool) : p.isEmpty = !decide (0 < decodeNat p) := by
  cases p with
  | nil => rfl
  | cons b p =>
    have : decodeNat (b :: p) ≠ 0 := fun h => by simpa using (decodeNat_eq_zero_iff _).mp h
    simp only [List.isEmpty_cons, Nat.pos_iff_ne_zero, ne_eq, this, not_false_eq_true,
      decide_true, Bool.not_true]

-- A raw list of Booleans that decodes is the frames of its entries.
private theorem bools_of_decode {r : List Bool} {bs : List Bool}
    (h : bitDecode (α := List Bool) r = some bs) : r = (bs.map fun b => delimit [b]).flatten := by
  obtain ⟨ps, rfl, hf⟩ := frames_of_decode h
  clear h
  induction hf with
  | nil => rfl
  | cons hp _ ih => simp [bool_eq_of_decode hp, ih]

private theorem frameLt_append_empty {α : Type} [BitstringEncoding α] (K : List Bool)
    {r : List Bool} {as : List α} (h : bitDecode (α := List α) r = some as) :
    frameLt K (r ++ delimit []) = decide (decodeNat K < as.length + 1) := by
  obtain ⟨ps, rfl, hf⟩ := frames_of_decode h
  have he : (ps.map delimit).flatten ++ delimit [] = ((ps ++ [[]]).map delimit).flatten := by
    simp
  rw [he, frameLt, undelimitBlocks_flatten_delimit]
  simp [hf.length_eq]

private theorem trueFrames_frames : ∀ bs : List Bool,
    trueFrames (bs.map fun b => delimit [b]).flatten =
      (((bs.filter fun b => b).map fun _ => ([] : List Bool)).map delimit).flatten
  | [] => rfl
  | b :: bs => by
    have ih := trueFrames_frames bs
    unfold trueFrames at ih ⊢
    simp only [delimit, List.map_cons, List.flatten_cons] at ih ⊢
    cases b
    · simp [scan, trueStep, ih]
    · simp only [scan, trueStep, ih, List.filter_cons, ↓reduceIte, List.map_cons,
        List.flatten_cons, List.nil_append, List.cons_append]
      rfl

private theorem frameLt_trueFrames (K : List Bool) {r : List Bool} {bs : List Bool}
    (h : bitDecode (α := List Bool) r = some bs) :
    frameLt K (trueFrames r) = decide (decodeNat K < (bs.filter fun b => b).length) := by
  rw [bools_of_decode h, trueFrames_frames, frameLt, undelimitBlocks_flatten_delimit]
  simp

private theorem nodupRaw_eq {r : List Bool} {s : List ℕ} (h : bitDecode r = some s) :
    nodupRaw r = decide s.Nodup := by
  obtain ⟨ps, rfl, hf⟩ := frames_of_decode h
  have hmap : frameMap natStep natFinish none (ps.map delimit).flatten =
      ((s.map encodeNat).map delimit).flatten := by
    rw [frameMap_frames]
    clear h
    induction hf with
    | nil => rfl
    | cons hp _ ih =>
      simp only [scan_nat, Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode] at ih ⊢
      simp only [List.map_cons, List.flatten_cons, ih, decodeNat_of_decode hp]
  have hinj : Function.Injective encodeNat := Function.LeftInverse.injective decode_encodeNat
  rw [nodupRaw, hmap, FrameCount.countCheck, undelimitBlocks_flatten_delimit]
  simp only [List.all_map, Function.comp_def, List.count_map_of_injective _ _ hinj,
    List.length_cons, List.length_nil]
  rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_iff, List.nodup_iff_count_le_one]
  constructor
  · intro hall a
    by_cases ha : a ∈ s
    · have := hall a ha
      simp only [beq_iff_eq, decide_eq_false_iff_not, not_le] at this
      omega
    · rw [List.count_eq_zero_of_not_mem ha]
      exact Nat.zero_le _
  · intro hle a _
    have := hle a
    simp only [beq_iff_eq, decide_eq_false_iff_not, not_le]
    omega

private theorem ltRaw_eq (N : List Bool) {v : List Bool} {x : ℕ} (h : bitDecode v = some x) :
    ltRaw N v = decide (x < decodeNat N) := by
  rw [ltRaw, decodeNat_of_decode h]

private theorem entriesRaw_eq (N : List Bool) {s : List Bool} {xs : List ℕ}
    (h : bitDecode s = some xs) : entriesRaw N s = xs.all fun v => decide (v < decodeNat N) :=
  allF_decode h fun _ _ hv => ltRaw_eq N hv

private theorem memRaw_eq {t x : List Bool} {ts : List ℕ} {v : ℕ} (ht : bitDecode t = some ts)
    (hx : bitDecode x = some v) : memRaw t x = ts.any fun y => decide (y = v) :=
  anyF_decode ht fun y w hy => by rw [eqRaw, decodeNat_of_decode hy, decodeNat_of_decode hx]

private theorem subRaw_eq {t s : List Bool} {ts ss : List ℕ} (ht : bitDecode t = some ts)
    (hs : bitDecode s = some ss) : subRaw t s = subB ss ts :=
  allF_decode hs fun _ _ hx => memRaw_eq ht hx

private theorem sameRaw_eq {s t : List Bool} {ss ts : List ℕ} (hs : bitDecode s = some ss)
    (ht : bitDecode t = some ts) : sameRaw s t = sameB ss ts := by
  rw [sameRaw, subRaw_eq ht hs, subRaw_eq hs ht, sameB]

private theorem rowRaw_eq {C s d : List Bool} {Cs : List (List ℕ)} {ss : List ℕ} {ds : List Bool}
    (hC : bitDecode C = some Cs) (hs : bitDecode s = some ss) (hd : bitDecode d = some ds) :
    rowRaw C s d = rowB Cs ss ds := by
  rw [rowRaw, all2_decode (Q := fun t b => b == sameB ss t) hC hd (fun t bb ts b ht hb => by
    rw [bitRaw, bool_eq_of_decode hb, List.headD_cons, sameRaw_eq hs ht]), frameLt_trueFrames _ hd,
    rowB]
  rfl

private theorem unionRaw_eq {C a m : List Bool} {Cs : List (List ℕ)} {v : ℕ} {ms : List Bool}
    (hC : bitDecode C = some Cs) (ha : bitDecode a = some v) (hm : bitDecode m = some ms) :
    unionRaw C a m = unionB Cs v ms := by
  rw [unionRaw, all2_decode (Q := fun s b => !b || !(s.any fun y => decide (y = v))) hC hm
    (fun s bb ss b hs hb => by
      rw [notHereRaw, bool_eq_of_decode hb, List.headD_cons, memRaw_eq hs ha]), unionB]

private theorem pairsRaw_eq {C T U : List Bool} {Cs : List (List ℕ)} {Ts : List (List Bool)}
    {Us : List ℕ} (hC : bitDecode C = some Cs) (hT : bitDecode T = some Ts)
    (hU : bitDecode U = some Us) :
    allF rowPairRaw (delimit C ++ (delimit T ++ U)) U =
      Us.all fun a => Us.all fun b =>
        decide (a = b) || Ts.any fun m => unionB Cs a m != unionB Cs b m := by
  refine allF_decode hU fun a va ha => ?_
  rw [rowPairRaw, firstFrame_delimit, afterFrame_delimit, firstFrame_delimit, afterFrame_delimit]
  refine allF_decode hU fun b vb hb => ?_
  rw [pairRaw, firstFrame_delimit, afterFrame_delimit, firstFrame_delimit, afterFrame_delimit,
    decodeNat_of_decode ha, decodeNat_of_decode hb, anyF_decode hT fun m ms hm => by
      rw [sepRaw, firstFrame_delimit, afterFrame_delimit, firstFrame_delimit, afterFrame_delimit,
        unionRaw_eq hC ha hm, unionRaw_eq hC hb hm]]

-- On a decoded instance and certificate, the raw check is the check.
private theorem checkRaw_eq {x w : List Bool} {i : MinimumTestSetInstance} {c : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) : checkRaw x w = check i c := by
  obtain ⟨n, C, K⟩ := i
  obtain ⟨U, D, T⟩ := c
  obtain ⟨hN, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hC, hK⟩ := decode_pair_fields hx₁
  obtain ⟨hU, hw₁⟩ := decode_pair_fields hw
  obtain ⟨hD, hT⟩ := decode_pair_fields hw₁
  rw [checkRaw, check, allF_decode hC (fun s xs hs => entriesRaw_eq _ hs),
    allF_decode hC (Q := fun s => decide s.Nodup) (fun s xs hs => nodupRaw_eq hs),
    all2_decode hC hD (fun s d ss ds hs hd => rowRaw_eq hC hs hd),
    frameLt_append_empty _ hC, frameCountEq_decode hU, allF_decode hU (fun v x hv => ltRaw_eq _ hv),
    nodupRaw_eq hU, frameLt_decode hT, allF_decode hT (Q := fun m =>
      decide (C.length = m.length) && (C.zip m).all fun _ => true)
      (fun m ms hm => by
        rw [lenRaw]
        exact all2_decode (Q := fun _ _ => true) hC hm fun _ _ _ _ _ _ => rfl),
    pairsRaw_eq hC hT hU, isEmpty_eq, decodeNat_of_decode hN, decodeNat_of_decode hK, Bool.not_not]

/-! ### The verifier is polynomial-time -/

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hLt : IsPolyTime fun s => ltRaw (firstFrame s) (afterFrame s) := polyNatLt hA hF
  have hEntries : IsPolyTime fun s => entriesRaw (firstFrame s) (afterFrame s) :=
    polyAllF hLt hF hA
  have hNodup : IsPolyTime nodupRaw :=
    (polyPair (polyFrameMap natStep natFinish none)
      (Cslib.Complexity.isPolyTime_const (α := List Bool) [true, true])).comp
      (FrameCount.isPolyTime_countCheck false)
  have hNodupF : IsPolyTime fun s => nodupFRaw (firstFrame s) (afterFrame s) := hA.comp hNodup
  have hEq : IsPolyTime fun s => eqRaw (firstFrame s) (afterFrame s) := polyNatEq hA hF
  have hMemAt {T Y : List Bool → List Bool} (hT : IsPolyTime T) (hY : IsPolyTime Y) :
      IsPolyTime fun s => memRaw (T s) (Y s) := polyAnyF hEq hY hT
  have hMem : IsPolyTime fun s => memRaw (firstFrame s) (afterFrame s) := hMemAt hF hA
  have hSub {T S : List Bool → List Bool} (hT : IsPolyTime T) (hS : IsPolyTime S) :
      IsPolyTime fun s => subRaw (T s) (S s) := polyAllF hMem hT hS
  have hBit : IsPolyTime fun s =>
      bitRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    combine (· == ·) (polyHead (hA.comp hA))
      (combine Bool.and (hSub (hA.comp hF) hF) (hSub hF (hA.comp hF)))
  have hTrue := polyScan trueStep (fun _ => []) none
  have hOne := Cslib.Complexity.isPolyTime_const (α := List Bool) [true]
  have hRow : IsPolyTime fun s =>
      rowRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    combine Bool.and (polyAll2 hBit (hA.comp hF) hF (hA.comp hA))
      (polyNotB (polyFrameLt hOne ((hA.comp hA).comp hTrue)))
  have hNotHere : IsPolyTime fun s =>
      notHereRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    combine Bool.or (polyNotB (polyHead (hA.comp hA))) (polyNotB (hMemAt (hA.comp hF) hF))
  have hUnion {C a m : List Bool → List Bool} (hC : IsPolyTime C) (ha : IsPolyTime a)
      (hm : IsPolyTime m) : IsPolyTime fun s => unionRaw (C s) (a s) (m s) :=
    polyNotB (polyAll2 hNotHere ha hC hm)
  have hSep : IsPolyTime fun s => sepRaw (firstFrame s) (afterFrame s) :=
    combine (· != ·) (hUnion (hF.comp hF) ((hF.comp hA).comp hF) hA)
      (hUnion (hF.comp hF) ((hF.comp hA).comp hA) hA)
  have hPair : IsPolyTime fun s => pairRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNatEq ((hF.comp hA).comp hA) hA)
      (polyAnyF hSep (polyPack (hF.comp hF) (polyPack ((hF.comp hA).comp hA) hA))
        ((hF.comp hA).comp hF))
  have hRowPair : IsPolyTime fun s => rowPairRaw (firstFrame s) (afterFrame s) :=
    polyAllF hPair (polyPack (hF.comp hF) (polyPack ((hF.comp hA).comp hF) hA))
      ((hF.comp hA).comp hA)
  have hNil := Cslib.Complexity.isPolyTime_const (α := List Bool) ([] : List Bool)
  have hLen : IsPolyTime fun s => lenRaw (firstFrame s) (afterFrame s) :=
    polyAll2 (P := trueRaw) (Cslib.Complexity.isPolyTime_const true) hNil hF hA
  have hEmpty := Cslib.Complexity.isPolyTime_const (α := List Bool) (delimit [])
  have hN := hX.comp hF
  have hC := (hX.comp hA).comp hF
  have hK := (hX.comp hA).comp hA
  have hU := hW.comp hF
  have hD := (hW.comp hA).comp hF
  have hT := (hW.comp hA).comp hA
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (polyAllF hEntries hN hC) (polyAllF hNodupF hNil hC)) (polyAll2 hRow hC hC hD))
    (polyNotB (hK.comp polyIsEmpty))) (polyFrameLt hK (polyAppend hC hEmpty)))
    (polyFrameCountEq hN hU)) (polyAllF hLt hN hU)) (hU.comp hNodup))
    (polyNotB (polyFrameLt hK hT))) (polyAllF hLen hC hT))
    (polyAllF hRowPair (polyPack hC (polyPack hT hU)) hU)

private theorem polyVerify : IsPolyTime verify :=
  polyVerifyOf (polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_list polyDecodable_nat)) polyDecodable_nat))
    (polyDecodable_prod (polyDecodable_list polyDecodable_nat) (polyDecodable_prod
      (polyDecodable_list (polyDecodable_list polyDecodable_bool))
      (polyDecodable_list (polyDecodable_list polyDecodable_bool))))
    polyCheckRaw

/-! ### The certificate is short -/

-- In a feasible instance at most one element lies in no test, so `n` is at most the number of
-- entries of the tests plus one.
private theorem le_entries_of_feasible {i : MinimumTestSetInstance}
    (hf : MinimumTestSetUnionsFeasible i) : i.1 ≤ i.2.1.flatten.length + 1 := by
  classical
  obtain ⟨T, hT, -, hsep⟩ := hf
  set V := i.2.1.flatten
  have h₁ := List.length_eq_countP_add_countP (fun a => decide (a ∈ V)) (l := List.range i.1)
  have h₂ : (List.range i.1).countP (fun a => decide (a ∈ V)) ≤ V.length := by
    rw [List.countP_eq_length_filter]
    refine ((List.nodup_range.filter _).subperm fun a ha => ?_).length_le
    simpa using (List.mem_filter.mp ha).2
  have h₃ : (List.range i.1).countP (fun a => decide ¬decide (a ∈ V) = true) ≤ 1 := by
    rw [List.countP_eq_length_filter]
    have hnd := (List.nodup_range (n := i.1)).filter (fun a => decide ¬decide (a ∈ V) = true)
    have hmem : ∀ a ∈ (List.range i.1).filter (fun a => decide ¬decide (a ∈ V) = true),
        a < i.1 ∧ a ∉ V := by
      intro a ha
      simpa using List.mem_filter.mp ha
    generalize (List.range i.1).filter (fun a => decide ¬decide (a ∈ V) = true) = L at hnd hmem
    match L, hnd, hmem with
    | [], _, _ => simp
    | [_], _, _ => simp
    | a :: b :: L, hnd, hmem =>
      exfalso
      have hab : a ≠ b := fun h => (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self)
      obtain ⟨ha, haV⟩ := hmem a List.mem_cons_self
      obtain ⟨hb, hbV⟩ := hmem b (List.mem_cons_of_mem _ List.mem_cons_self)
      obtain ⟨t, ht, hx⟩ := hsep a ha b hb hab
      have hV : ∀ x, (∃ s ∈ t, x ∈ s) → x ∈ V := fun x ⟨s, hs, hx⟩ =>
        List.mem_flatten.mpr ⟨s, (hT t ht).subset hs, hx⟩
      rcases hx with ⟨hax, -⟩ | ⟨-, hbx⟩
      · exact haV (hV a hax)
      · exact hbV (hV b hbx)
  simp only [List.length_range] at h₁
  omega

-- The certificate of a collection has at most `32 (|x| + 1)²` bits on an encoding `x` of a
-- well-formed instance.
private theorem length_certOf_le {x : List Bool} {i : MinimumTestSetInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) (hf : MinimumTestSetUnionsFeasible i)
    {T : List (List (List ℕ))} (hT : ∀ t ∈ T, t.Sublist i.2.1) (hTK : T.length ≤ i.2.2) :
    (bitEncode (certOf i.1 i.2.1 T)).length ≤ 32 * (x.length + 1) ^ 2 := by
  have hn := le_entries_of_feasible hf
  obtain ⟨n, C, K⟩ := i
  obtain ⟨-, -, -, hKC⟩ := hw
  dsimp only at hn hT hTK hKC ⊢
  obtain ⟨Np, r, rfl, hNp, hr⟩ := decoded_pair_parts hx
  obtain ⟨Cp, Kp, rfl, hCp, -⟩ := decoded_pair_parts hr
  have hCl := decoded_list_length_le hCp
  have hsum := sum_le_of_decode List.length (fun b a hb => decoded_list_length_le hb) hCp
  have hns := size_decodeNat_le Np
  rw [decodeNat_of_decode hNp] at hns
  rw [List.length_flatten] at hn
  simp only [List.length_append, length_delimit]
  set X := 2 * Np.length + 1 + (2 * Cp.length + 1 + Kp.length) with hX
  have hU := list_nat_encode_length_le (List.range n) n.size fun a ha =>
    Nat.size_le_size (List.mem_range.mp ha).le
  have hD := length_encode_list_le (C.map fun s => C.map (sameB s)) (3 * C.length)
      fun row hrow => by
    obtain ⟨s, -, rfl⟩ := List.mem_map.mp hrow
    rw [length_bitEncode_bits, List.length_map]
  have hM := length_encode_list_le (T.map (maskOf C)) (3 * C.length) fun m hm => by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hm
    rw [length_bitEncode_bits, (maskOf_spec (hT t ht)).1]
  simp only [List.length_range, List.length_map] at hU hD hM
  change (delimit (bitEncode (List.range n)) ++
    (delimit (bitEncode (C.map fun s => C.map (sameB s))) ++
      bitEncode (T.map (maskOf C)))).length ≤ _
  simp only [List.length_append, length_delimit]
  have h₁ : n * (2 * n.size + 1) ≤ (X + 1) * (2 * (X + 1) + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h₂ : C.length * (2 * (3 * C.length) + 1) ≤ X * (6 * X + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h₃ : T.length * (2 * (3 * C.length) + 1) ≤ X * (6 * X + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  nlinarith

/-- **MINIMUM TEST SET with unions of tests belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem minimumTestSetUnions_mem_NP :
    minimumTestSetUnionsDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 32 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := MinimumTestSetInstance) x with
  | none =>
    simp [minimumTestSetUnionsDec, hx, verify, verifyOf_of_decode_none_left hx]
  | some i =>
    simp only [minimumTestSetUnionsDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨T, hT, hTK, hsep⟩ := hf
      refine ⟨bitEncode (certOf i.1 i.2.1 T), ?_, ?_⟩
      · simpa using length_certOf_le hx hw ⟨T, hT, hTK, hsep⟩ hT hTK
      · rw [verify, verifyOf_of_decode hx (bitDecode_bitEncode _),
          checkRaw_eq hx (bitDecode_bitEncode _)]
        exact check_complete hw hT hTK hsep
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, verifyOf_of_decode_none_right hw] at hv
      | some c =>
        rw [verify, verifyOf_of_decode hx hw, checkRaw_eq hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.MinimumTestSetUnions

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoDimensionalConsecutiveSetsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.SSVerifierSum
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
public import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Logics.Propositional.CookReckhowProperties
import MathlibExt.Computability.TuringMachine.Composition

/-!
# 2-DIMENSIONAL CONSECUTIVE SETS belongs to NP

A certificate is a triple `(X, G, L)` of two lists `X` and `G` of natural numbers, which give the
symbol `X[i]` the value `G[i]`, and a list `L` of triples `(l, e, V)` of two natural numbers and a
list of natural numbers. The check `check i (X, G, L)` asks that every subset lists distinct
symbols below the alphabet size, that `X` and `G` have the same length and the entries of `X` are
pairwise distinct, that `L` has as many triples as there are subsets, and that each subset `Σⱼ`
and the triple `(l, e, V)` at the same position in `L` satisfy:

* `V` has one entry per entry of `Σⱼ`, and for each position `k` there is a position `i` with
  `X[i] = Σⱼ[k]` and `G[i] = V[k]`;
* the entries of `V` are pairwise distinct;
* `l + |Σⱼ| = e`;
* every entry `v` of `V` satisfies `l ≤ v < e`.

The module proves:

* `check_sound`: if an instance and a certificate pass the check, the instance is well formed
  and has an assignment as `TwoDimensionalConsecutiveSetsFeasible` asks: the symbol `X[i]` gets
  the value `G[i]`, and any symbol that is not an entry of `X` gets `0`.
* `check_complete`: a well-formed instance with an assignment `g` and left ends as
  `TwoDimensionalConsecutiveSetsFeasible` asks passes the check with the certificate made of the
  list `X` of the distinct entries of the subsets, the list `G` of their values under `g`, and
  one triple `(l, l + |Σⱼ|, V)` per subset `Σⱼ`, where `l` is the left end of `Σⱼ` and `V` lists
  the values of `g` on the entries of `Σⱼ`, in order.
* `exists_small`: a feasible instance whose subsets list distinct symbols has such an assignment
  and left ends that are at most the number `N` of entries of all the subsets together: replace
  each value and each left end `v` by the number of values below `v` that the given assignment
  takes on the entries of the subsets.
* `length_certificateOf_le`: on an encoding `x` of a well-formed instance, the certificate of an
  assignment whose values and left ends are at most `|x|` has at most `30 (|x| + 1)³` bits.
* `checkRaw_eq`: the raw check `checkRaw`, which reads the bit strings with the loops over frames
  of `Cslib.Complexity.PolynomialEncoding.FrameLoop` and takes polynomial time (`polyCheckRaw`),
  is the check on decoded instances and certificates. Distinctness is the frame-multiplicity
  check `Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck` on the normalized entries, and
  `l + |Σⱼ| = e` is decided by the SUBSET-SUM verifier `Cslib.Complexity.Karp.SSVerify.ssCheck`
  on the numbers `l, 1, …, 1` (one `1` per entry of `Σⱼ`), with target `e` and every number
  chosen.
* `twoDimensionalConsecutiveSets_mem_NP`: 2-DIMENSIONAL CONSECUTIVE SETS belongs to NP, with the
  verifier that asks that the instance and the certificate decode and that `checkRaw` passes. On
  an encoding `x` of an instance, `N ≤ |x|`, so the certificate of the assignment that
  `exists_small` gives is short.

## Implementation notes

The layout follows `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`: the assignment
read off the table in `check_sound`, and the structure of `checkRaw_eq`, `polyCheckRaw`,
`length_certificateOf_le` and of the proof of `twoDimensionalConsecutiveSets_mem_NP`, follow it.
The helpers copied or closely adapted from other modules' private code are gathered in the
section "Copied helpers", each with its source: the normalizing scan of
`CSLibExt.Complexity.NPComplete.KAnonymityMemNP` and its use with `countCheck`, and the verifier
of `ConjunctiveBooleanQueryMemNP`, made generic in the instance type, the certificate type and the
raw check.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TwoDimensionalConsecutiveSets

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (scan polyPair marks marks_frames polyBlocks)
open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### The check on decoded instances -/

/-- The certificate: lists `X` and `G`, which give the symbol `X[i]` the value `G[i]`, and a list
of triples `(l, e, V)`, each meant as a left end, a right end and the values on the entries of
one subset. -/
private abbrev Certificate := List ℕ × List ℕ × List (ℕ × ℕ × List ℕ)

/-- A subset lists distinct symbols below the alphabet size `s`. -/
private def setOk (s : ℕ) (S : List ℕ) : Bool :=
  decide S.Nodup && S.all fun x => decide (x < s)

/-- The triple `(l, e, V)` of a subset `S`: `V` is as long as `S` and, at each position, the
entries of `S` and `V` form a pair of entries of `X` and `G` at the same position; the entries of
`V` are distinct; `l + |S| = e`; and every entry `v` of `V` satisfies `l ≤ v < e`. -/
private def itemOk (X G S : List ℕ) (it : ℕ × ℕ × List ℕ) : Bool :=
  (decide (S.length = it.2.2.length) && (S.zip it.2.2).all fun p => (X.zip G).contains p) &&
    decide it.2.2.Nodup && decide (it.1 + S.length = it.2.1) &&
    it.2.2.all fun v => !decide (v < it.1) && decide (v < it.2.1)

/-- The check of a certificate against a decoded instance. -/
private def check (i : TwoDimensionalConsecutiveSetsInstance) (c : Certificate) : Bool :=
  i.2.all (setOk i.1) && (decide (c.1.length = c.2.1.length) && decide c.1.Nodup) &&
    (decide (i.2.length = c.2.2.length) &&
      (i.2.zip c.2.2).all fun p => itemOk c.1 c.2.1 p.1 p.2)

/-- **Soundness.** A passing certificate gives a well-formed instance with an assignment as
`TwoDimensionalConsecutiveSetsFeasible` asks. -/
private theorem check_sound {i : TwoDimensionalConsecutiveSetsInstance} {c : Certificate}
    (h : check i c = true) : WellFormed i ∧ TwoDimensionalConsecutiveSetsFeasible i := by
  classical
  obtain ⟨s, C⟩ := i
  obtain ⟨X, G, L⟩ := c
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hC, hXG, hX⟩, hlen, hL⟩ := h
  -- The symbol `X[i]` takes the value `G[i]`, any other symbol `0`.
  let g : ℕ → ℕ := fun x => if hx : ∃ v, (x, v) ∈ X.zip G then Classical.choose hx else 0
  have hg : ∀ x v, (x, v) ∈ X.zip G → g x = v := by
    intro x v hv
    have hx : ∃ v, (x, v) ∈ X.zip G := ⟨v, hv⟩
    have hc := Classical.choose_spec hx
    have hnd : ((X.zip G).map Prod.fst).Nodup := by
      rw [List.map_fst_zip hXG.le]
      exact hX
    simp only [g, hx, dite_true]
    exact (Prod.mk.inj (List.inj_on_of_nodup_map hnd hc hv rfl)).2
  refine ⟨fun S hS => ?_, g, fun S hS => ?_⟩
  · have hS' := hC S hS
    simp only [setOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hS'
    exact hS'
  · change S ∈ C at hS
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hS
    have hkL : k < L.length := hlen ▸ hk
    have hmem : (C[k], L[k]) ∈ C.zip L := by
      rw [List.mem_iff_getElem]
      exact ⟨k, by simp [hk, hkL], List.getElem_zip⟩
    have hit := hL _ hmem
    generalize L[k] = it at hit
    obtain ⟨l, e, V⟩ := it
    simp only [itemOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.contains_iff_mem, Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at hit
    obtain ⟨⟨⟨⟨hSV, hpairs⟩, hnd⟩, hle⟩, hrange⟩ := hit
    have hV : C[k].map g = V := by
      have h₂ : List.Forall₂ (fun a b => g a = b) C[k] V :=
        List.forall₂_iff_zip.mpr ⟨hSV, fun {a b} hab => hg _ _ (hpairs _ hab)⟩
      rw [← List.forall₂_map_left_iff (R := fun a b => a = b), List.forall₂_eq_eq_eq] at h₂
      exact h₂
    refine ⟨fun x hx y hy hxy => List.inj_on_of_nodup_map (hV ▸ hnd) hx hy hxy, l,
      fun x hx => ?_⟩
    obtain ⟨h₁, h₂⟩ := hrange _ (hV ▸ List.mem_map_of_mem hx)
    exact ⟨h₁, by omega⟩

/-- The certificate of an assignment `g` with left ends `lo`. -/
private def certificateOf (C : List (List ℕ)) (g : ℕ → ℕ) (lo : List ℕ → ℕ) : Certificate :=
  (C.flatten.dedup, C.flatten.dedup.map g,
    C.map fun S => (lo S, lo S + S.length, S.map g))

/-- **Completeness.** A well-formed instance with an assignment `g` and left ends `lo` as
`TwoDimensionalConsecutiveSetsFeasible` asks passes the certificate of `g` and `lo`. -/
private theorem check_complete {i : TwoDimensionalConsecutiveSetsInstance} (hw : WellFormed i)
    {g : ℕ → ℕ} {lo : List ℕ → ℕ}
    (hg : ∀ S ∈ i.2, (∀ x ∈ S, ∀ y ∈ S, g x = g y → x = y) ∧
      ∀ x ∈ S, lo S ≤ g x ∧ g x < lo S + S.length) :
    check i (certificateOf i.2 g lo) = true := by
  obtain ⟨s, C⟩ := i
  dsimp only at hw hg ⊢
  simp only [check, certificateOf, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.length_map]
  refine ⟨⟨fun S hS => ?_, trivial, decide_eq_true (List.nodup_dedup _)⟩, trivial,
    fun p hp => ?_⟩
  · simp only [setOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    exact hw S hS
  · rw [← List.map_prod_left_eq_zip] at hp
    obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hp
    obtain ⟨hinj, hrange⟩ := hg S hS
    simp only [itemOk, List.length_map, decide_true, Bool.true_and, Bool.and_eq_true,
      decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
      List.mem_map]
    refine ⟨⟨⟨fun q hq => ?_, (hw S hS).1.map_on hinj⟩, by simp⟩, ?_⟩
    · rw [← List.map_prod_left_eq_zip] at hq
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
      rw [List.contains_iff_mem, ← List.map_prod_left_eq_zip]
      exact List.mem_map.mpr ⟨x, List.mem_dedup.mpr (List.mem_flatten.mpr ⟨S, hS, hx⟩), rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact hrange x hx

/-- **Small assignments suffice.** A feasible instance whose subsets list distinct symbols has an
assignment and left ends as `TwoDimensionalConsecutiveSetsFeasible` asks that are at most the
number of entries of all the subsets together: replace each value and each left end `v` by the
number of values below `v` that the given assignment takes on the entries of the subsets. -/
private theorem exists_small {C : List (List ℕ)} (hnd : ∀ S ∈ C, S.Nodup) {g : ℕ → ℕ}
    (hg : ∀ S ∈ C, (∀ x ∈ S, ∀ y ∈ S, g x = g y → x = y) ∧
      ∃ l, ∀ x ∈ S, l ≤ g x ∧ g x < l + S.length) :
    ∃ (g' : ℕ → ℕ) (lo : List ℕ → ℕ), (∀ y, g' y ≤ C.flatten.length) ∧
      (∀ S, lo S ≤ C.flatten.length) ∧ ∀ S ∈ C, (∀ x ∈ S, ∀ y ∈ S, g' x = g' y → x = y) ∧
        ∀ x ∈ S, lo S ≤ g' x ∧ g' x < lo S + S.length := by
  have hex : ∀ S, ∃ l, S ∈ C → ∀ x ∈ S, l ≤ g x ∧ g x < l + S.length := by
    intro S
    by_cases hS : S ∈ C
    · obtain ⟨l, hl⟩ := (hg S hS).2
      exact ⟨l, fun _ => hl⟩
    · exact ⟨0, fun h => absurd h hS⟩
  choose lo hlo using hex
  -- The values of `g` on the entries of the subsets, and the number of them below `v`.
  set W := (C.flatten.map g).toFinset with hW
  let r : ℕ → ℕ := fun v => (W.filter (· < v)).card
  have hr : ∀ v, r v ≤ C.flatten.length := fun v =>
    (Finset.card_filter_le _ _).trans ((List.toFinset_card_le _).trans (by rw [List.length_map]))
  -- Every number from the left end of a subset up to, but not including, its left end plus its
  -- length is a value of `g` on an entry of that subset, so it lies in `W`.
  have hfill : ∀ S ∈ C, ∀ u, lo S ≤ u → u < lo S + S.length → u ∈ W := by
    intro S hS u hu₁ hu₂
    have himg : (S.map g).toFinset = Finset.Ico (lo S) (lo S + S.length) := by
      apply Finset.eq_of_subset_of_card_le
      · intro v hv
        simp only [List.mem_toFinset, List.mem_map] at hv
        obtain ⟨x, hx, rfl⟩ := hv
        rw [Finset.mem_Ico]
        exact hlo S hS x hx
      · rw [Nat.card_Ico, List.toFinset_card_of_nodup ((hnd S hS).map_on (hg S hS).1),
          List.length_map]
        omega
    have hu : u ∈ (S.map g).toFinset := by
      rw [himg, Finset.mem_Ico]
      exact ⟨hu₁, hu₂⟩
    simp only [List.mem_toFinset, List.mem_map] at hu
    obtain ⟨x, hx, rfl⟩ := hu
    simp only [hW, List.mem_toFinset, List.mem_map, List.mem_flatten]
    exact ⟨x, ⟨S, hS, hx⟩, rfl⟩
  have hkey : ∀ S ∈ C, ∀ x ∈ S, r (g x) = r (lo S) + (g x - lo S) := by
    intro S hS x hx
    obtain ⟨h₁, h₂⟩ := hlo S hS x hx
    have hsplit : W.filter (· < g x) = W.filter (· < lo S) ∪ Finset.Ico (lo S) (g x) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Ico]
      constructor
      · rintro ⟨hw, hlt⟩
        by_cases hws : w < lo S
        · exact Or.inl ⟨hw, hws⟩
        · exact Or.inr ⟨by omega, hlt⟩
      · rintro (⟨hw, hlt⟩ | ⟨hle, hlt⟩)
        · exact ⟨hw, by omega⟩
        · exact ⟨hfill S hS w hle (by omega), hlt⟩
    have hdisj : Disjoint (W.filter (· < lo S)) (Finset.Ico (lo S) (g x)) := by
      rw [Finset.disjoint_left]
      intro w hw hw'
      simp only [Finset.mem_filter, Finset.mem_Ico] at hw hw'
      omega
    change (W.filter (· < g x)).card = (W.filter (· < lo S)).card + (g x - lo S)
    rw [hsplit, Finset.card_union_of_disjoint hdisj, Nat.card_Ico]
  refine ⟨fun y => r (g y), fun S => r (lo S), fun y => hr _, fun S => hr _,
    fun S hS => ⟨fun x hx y hy hxy => ?_, fun x hx => ?_⟩⟩
  · have ex := hkey S hS x hx
    have ey := hkey S hS y hy
    have hx' := hlo S hS x hx
    have hy' := hlo S hS y hy
    exact (hg S hS).1 x hx y hy (by dsimp only at hxy; omega)
  · have ex := hkey S hS x hx
    have hx' := hlo S hS x hx
    dsimp only
    constructor <;> omega

/-! ### Copied helpers

Each helper of this section is copied or closely adapted from another module's private code, as
its note says.
-/

-- Copy of the private `natStep` of `KAnonymityMemNP.lean`.
private def natStep (_ : Option Bool) (b : Bool) : Option Bool × List Bool := (some b, [b])

-- Copy of the private `natFinish` of `KAnonymityMemNP.lean`.
private def natFinish (q : Option Bool) : List Bool := if q = some false then [true] else []

-- Copy of the private `scan_nat_aux` of `KAnonymityMemNP.lean`.
private theorem scan_nat_aux (p : List Bool) (q : Option Bool) :
    scan natStep natFinish q p = p ++ natFinish (p.getLast?.or q) := by
  induction p generalizing q with
  | nil => rfl
  | cons b p ih =>
    simp only [scan, natStep, ih, List.cons_append]
    cases p <;> simp [List.getLast?_cons]

-- Copy of the private `scan_nat` of `KAnonymityMemNP.lean`.
private theorem scan_nat (p : List Bool) : scan natStep natFinish none p = normalizeNat p := by
  rw [scan_nat_aux, normalizeNat]
  cases h : p.getLast? with
  | none => simp [natFinish]
  | some b => cases b <;> simp [natFinish]

-- Adapted from the private `canonRows` of `KAnonymityMemNP.lean`, on one level of frames.
/-- Normalizes the payload of every frame of a raw list of natural numbers. -/
private def canon : List Bool → List Bool :=
  Cslib.Complexity.PolynomialEncoding.FrameMap.frameMap natStep natFinish none

-- Adapted from the use of `countCheck` on `canonRows` in the private `verifyRaw` of
-- `KAnonymityMemNP.lean`.
/-- Tests that the entries of a raw list of natural numbers have pairwise distinct values: no
normalized entry occurs twice. -/
private def nodupRaw (S : List Bool) : Bool :=
  Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck false (canon S) [true, true]

-- Adapted from the private `canon_iff` and `countCheck_frames` of `KAnonymityMemNP.lean`.
private theorem nodupRaw_eq {S : List Bool} {l : List ℕ} (h : bitDecode S = some l) :
    nodupRaw S = decide l.Nodup := by
  rw [Cslib.Complexity.PolynomialEncoding.decode_list_nat] at h
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp h
  have hc : canon S = (((bs.map decodeNat).map encodeNat).map delimit).flatten := by
    rw [canon, Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb,
      Cslib.Complexity.PolynomialEncoding.FrameMap.frameMap_frames]
    simp [scan_nat, normalizeNat_eq_encode_decode, Function.comp_def]
  have hinj : Function.Injective encodeNat := Computability.encodingNatBool.encode_injective
  rw [nodupRaw, hc]
  simp only [Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck,
    undelimitBlocks_flatten_delimit]
  rw [Bool.eq_iff_iff, decide_eq_true_iff, ← List.nodup_map_iff hinj,
    List.nodup_iff_count_le_one]
  simp only [List.all_eq_true, beq_iff_eq, decide_eq_false_iff_not, List.length_cons,
    List.length_nil, not_le]
  constructor
  · intro h a
    by_cases ha : a ∈ (bs.map decodeNat).map encodeNat
    · have := h a ha
      omega
    · rw [List.count_eq_zero_of_not_mem ha]
      omega
  · intro h a _
    have := h a
    omega

-- Adapted from the private `verify` of `ConjunctiveBooleanQueryMemNP.lean`, for any instance
-- type, certificate type and raw check.
/-- The verifier for instances of type `α`, certificates of type `β` and the raw check
`checkRaw`: the instance and the certificate decode, and the raw check passes. -/
def verifyOf (α β : Type) [BitstringEncoding α] [BitstringEncoding β]
    (checkRaw : List Bool → List Bool → Bool) (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := α) q.1).isSome && (bitDecode (α := β) q.2).isSome && checkRaw q.1 q.2

-- Adapted from the private `polyVerify` of `ConjunctiveBooleanQueryMemNP.lean`, for any instance
-- type, certificate type and raw check.
/-- If successful decoding of `α` and `β` is polynomial-time testable and `checkRaw` runs in
polynomial time on any two polynomial-time bit-string maps, `verifyOf α β checkRaw` runs in
polynomial time on pairs of bit strings. -/
theorem polyVerifyOf {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (hα : PolyDecodable α) (hβ : PolyDecodable β) {checkRaw : List Bool → List Bool → Bool}
    (hc : ∀ {X W : List Bool → List Bool}, IsPolyTime X → IsPolyTime W →
      IsPolyTime fun s => checkRaw (X s) (W s)) :
    IsPolyTime (verifyOf α β checkRaw) := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw
    (combine Bool.and (combine Bool.and (hα _ hX) (hβ _ hW)) (hc hX hW)) fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verifyOf]

/-! ### The check on raw bit strings -/

/-- The entries of the raw list `xs` of natural numbers sum to `t`: the SUBSET-SUM verifier on the
instance with target `t` and the entries of `xs`, all normalized, with every number chosen (one
`true` of the mask per frame of `xs`). -/
private def sumIs (t xs : List Bool) : Bool :=
  Cslib.Complexity.Karp.SSVerify.ssCheck (canon (delimit t ++ xs)) (marks [true] xs)

/-- Read on `delimit (delimit X ++ G) ++ delimit x ++ v`: true when the raw lists `X` and `G` are
not both sequences of complete frames with the same number of frames, or when, at some position,
the values of their entries are those of `x` and `v`. The loop over `X` and `G` reads the pair
`(a, b)` of their entries at each position on `delimit (delimit x ++ v) ++ delimit a ++ b`. -/
private def takesRaw (XG x v : List Bool) : Bool :=
  !all2 (fun xv a b => !(decide (decodeNat a = decodeNat (firstFrame xv)) &&
    decide (decodeNat b = decodeNat (afterFrame xv)))) (delimit x ++ v) (firstFrame XG)
      (afterFrame XG)

/-- The triple `it = delimit l ++ delimit e ++ V` of a subset `S`, read on
`delimit (delimit X ++ G) ++ delimit S ++ it`: the sum test takes `l` and one number `1` per frame
of `S`, and the loop over `V` reads each entry `v` on `delimit (delimit l ++ e) ++ v`. -/
private def itemOkRaw (XG S it : List Bool) : Bool :=
  all2 takesRaw XG S (afterFrame (afterFrame it)) && nodupRaw (afterFrame (afterFrame it)) &&
    sumIs (firstFrame (afterFrame it)) (delimit (firstFrame it) ++ marks (delimit [true]) S) &&
    allF (fun le v => !decide (decodeNat v < decodeNat (firstFrame le)) &&
      decide (decodeNat v < decodeNat (afterFrame le)))
      (delimit (firstFrame it) ++ firstFrame (afterFrame it)) (afterFrame (afterFrame it))

/-- A subset `S`, read on `delimit s ++ S`. -/
private def setOkRaw (s S : List Bool) : Bool :=
  nodupRaw S && allF (fun s x => decide (decodeNat x < decodeNat s)) s S

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  allF setOkRaw (firstFrame x) (afterFrame x) &&
    (all2 (fun _ _ _ => true) [] (firstFrame w) (firstFrame (afterFrame w)) &&
      nodupRaw (firstFrame w)) &&
    all2 itemOkRaw (delimit (firstFrame w) ++ firstFrame (afterFrame w)) (afterFrame x)
      (afterFrame (afterFrame w))

/-! ### The raw check reads the decoded instance -/

private theorem sumIs_frames (t : List Bool) (bs : List (List Bool)) :
    sumIs t (bs.map delimit).flatten = decide ((bs.map decodeNat).sum = decodeNat t) := by
  have hc : canon (delimit t ++ (bs.map delimit).flatten) =
      Cslib.Complexity.Karp.encodeSS (bs.map decodeNat) (decodeNat t) := by
    rw [canon, show delimit t ++ (bs.map delimit).flatten = ((t :: bs).map delimit).flatten from
      rfl, Cslib.Complexity.PolynomialEncoding.FrameMap.frameMap_frames]
    simp [Cslib.Complexity.Karp.encodeSS, scan_nat, normalizeNat_eq_encode_decode,
      List.flatMap_def, Function.comp_def]
  rw [sumIs, hc, marks_frames, List.flatten_replicate_singleton, Bool.eq_iff_iff,
    Cslib.Complexity.Karp.SSVerify.ssCheck_encode,
    Cslib.Complexity.SSVerifierSum.pick_all _ _ (List.length_map _).le, decide_eq_true_iff]

private theorem takesRaw_eq (Xw Gw x v : List Bool) {X G : List ℕ} (hX : bitDecode Xw = some X)
    (hG : bitDecode Gw = some G) (hXG : X.length = G.length) :
    takesRaw (delimit Xw ++ Gw) x v = (X.zip G).contains (decodeNat x, decodeNat v) := by
  rw [takesRaw, firstFrame_delimit, afterFrame_delimit,
    all2_decode (Q := fun a b => !(decide (a = decodeNat x) && decide (b = decodeNat v))) hX hG
      (fun a b na nb ha hb => by
        simp only [firstFrame_delimit, afterFrame_delimit, Option.some.inj ha,
          Option.some.inj hb]),
    Bool.eq_iff_iff, List.contains_iff_mem]
  simp [hXG]

private theorem itemOkRaw_eq (Xw Gw S it : List Bool) {X G l : List ℕ}
    {item : ℕ × ℕ × List ℕ} (hX : bitDecode Xw = some X) (hG : bitDecode Gw = some G)
    (hXG : X.length = G.length) (hS : bitDecode S = some l) (hit : bitDecode it = some item) :
    itemOkRaw (delimit Xw ++ Gw) S it = itemOk X G l item := by
  obtain ⟨a, e, V⟩ := item
  obtain ⟨ha, hit'⟩ := decode_pair_fields hit
  obtain ⟨he, hV⟩ := decode_pair_fields hit'
  have ea : decodeNat (firstFrame it) = a := Option.some.inj ha
  have ee : decodeNat (firstFrame (afterFrame it)) = e := Option.some.inj he
  have hs : sumIs (firstFrame (afterFrame it))
      (delimit (firstFrame it) ++ marks (delimit [true]) S) = decide (a + l.length = e) := by
    have hS' := hS
    rw [Cslib.Complexity.PolynomialEncoding.decode_list_nat] at hS'
    obtain ⟨bs, hb, hl⟩ := Option.map_eq_some_iff.mp hS'
    rw [Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb, marks_frames,
      ← List.map_replicate,
      show delimit (firstFrame it) ++ ((List.replicate bs.length [true]).map delimit).flatten =
        ((firstFrame it :: List.replicate bs.length [true]).map delimit).flatten from rfl,
      sumIs_frames, ← hl]
    simp [ea, ee, show decodeNat [true] = 1 from rfl]
  simp only [itemOkRaw, itemOk, hs, nodupRaw_eq hV]
  rw [all2_decode hS hV (fun y z b c hy hz => by
      rw [takesRaw_eq _ _ _ _ hX hG hXG, Option.some.inj hy, Option.some.inj hz]),
    allF_decode (Q := fun v => !decide (v < a) && decide (v < e)) hV (fun y c hy => by
      simp only [firstFrame_delimit, afterFrame_delimit, Option.some.inj hy, ea, ee])]

private theorem setOkRaw_eq (sp S : List Bool) {l : List ℕ} (hS : bitDecode S = some l) :
    setOkRaw sp S = setOk (decodeNat sp) l := by
  simp only [setOkRaw, setOk, nodupRaw_eq hS]
  rw [allF_decode hS (fun y c hy => by rw [Option.some.inj hy])]

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : TwoDimensionalConsecutiveSetsInstance}
    {c : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    checkRaw x w = check i c := by
  obtain ⟨s, C⟩ := i
  obtain ⟨X, G, L⟩ := c
  obtain ⟨hs, hC⟩ := decode_pair_fields hx
  obtain ⟨hX, hw'⟩ := decode_pair_fields hw
  obtain ⟨hG, hL⟩ := decode_pair_fields hw'
  have es : decodeNat (firstFrame x) = s := Option.some.inj hs
  have hall : ((X.zip G).all fun _ => true) = true := by simp
  simp only [checkRaw, check, nodupRaw_eq hX]
  rw [allF_decode hC (fun S l hS => by rw [setOkRaw_eq _ S hS, es]),
    all2_decode (Q := fun _ _ => true) hX hG (fun _ _ _ _ _ _ => rfl), hall, Bool.and_true]
  -- `itemOkRaw` reads `itemOk` when `X` and `G` have the same length; otherwise both checks fail.
  by_cases hXG : X.length = G.length
  · rw [all2_decode hC hL (fun S it l item hS hit => itemOkRaw_eq _ _ S it hX hG hXG hS hit)]
  · simp [hXG]

/-! ### The raw check takes polynomial time -/

private theorem polyNodupRaw {f : List Bool → List Bool} (hf : IsPolyTime f) :
    IsPolyTime fun s => nodupRaw (f s) :=
  (polyPair (hf.comp (Cslib.Complexity.PolynomialEncoding.FrameMap.polyFrameMap _ _ _))
    (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst [true, true])).comp
    (Cslib.Complexity.PolynomialEncoding.FrameCount.isPolyTime_countCheck false)

private theorem polySumIs {t xs : List Bool → List Bool} (ht : IsPolyTime t)
    (hxs : IsPolyTime xs) : IsPolyTime fun s => sumIs (t s) (xs s) :=
  (polyPair ((polyPack ht hxs).comp
    (Cslib.Complexity.PolynomialEncoding.FrameMap.polyFrameMap _ _ _))
    (hxs.comp (polyBlocks _ _ _))).comp Cslib.Complexity.Karp.isPolyTime_ssCheck

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hSet : IsPolyTime fun s => setOkRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNodupRaw hA)
      (polyAllF (P := fun s x => decide (decodeNat x < decodeNat s)) (polyNatLt hA hF) hF hA)
  have hTakes : IsPolyTime fun s => takesRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyNotB (polyAll2 (polyNotB (combine Bool.and (polyNatEq (hA.comp hF) (hF.comp hF))
      (polyNatEq (hA.comp hA) (hF.comp hA)))) (polyPack (hA.comp hF) (hA.comp hA)) (hF.comp hF)
      (hF.comp hA))
  have hRange : IsPolyTime fun s => !decide (decodeNat (afterFrame s) <
      decodeNat (firstFrame (firstFrame s))) &&
        decide (decodeNat (afterFrame s) < decodeNat (afterFrame (firstFrame s))) :=
    combine Bool.and (polyNotB (polyNatLt hA (hF.comp hF))) (polyNatLt hA (hF.comp hA))
  have hS := hA.comp hF
  have hIt := hA.comp hA
  have hV := (hIt.comp hA).comp hA
  have hl := hIt.comp hF
  have he := (hIt.comp hA).comp hF
  have hItem : IsPolyTime fun s => itemOkRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.and (combine Bool.and (combine Bool.and (polyAll2 hTakes hF hS hV)
      (polyNodupRaw hV))
      (polySumIs he (polyPack hl (hS.comp (polyBlocks _ _ _)))))
      (polyAllF hRange (polyPack hl he) hV)
  have hs := hX.comp hF
  have hC := hX.comp hA
  have hXs := hW.comp hF
  have hGs := (hW.comp hA).comp hF
  have hL := (hW.comp hA).comp hA
  exact combine Bool.and (combine Bool.and (polyAllF hSet hs hC)
    (combine Bool.and (polyAll2 (P := fun _ _ _ => true)
      (Cslib.Complexity.isPolyTime_const (α := List Bool) true)
      (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst []) hXs hGs)
      (polyNodupRaw hXs)))
    (polyAll2 hItem (polyPack hXs hGs) hC hL)

/-! ### The certificate is short -/

/-- **The certificate is short.** The certificate of an assignment whose values and left ends
are at most `|x|` is at most `30 (|x| + 1)³` bits long on an encoding `x` of a well-formed
instance. -/
private theorem length_certificateOf_le {x : List Bool}
    {i : TwoDimensionalConsecutiveSetsInstance} (hx : bitDecode x = some i) (hw : WellFormed i)
    {g : ℕ → ℕ} {lo : List ℕ → ℕ} (hg : ∀ y, g y ≤ x.length) (hlo : ∀ S, lo S ≤ x.length) :
    (bitEncode (certificateOf i.2 g lo)).length ≤ 30 * (x.length + 1) ^ 3 := by
  obtain ⟨s, C⟩ := i
  obtain ⟨sp, Cp, rfl, hsp, hCp⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  have es : decodeNat sp = s := Option.some.inj hsp
  set n := (delimit sp ++ Cp).length with hn
  have hspn : sp.length ≤ n := by simp [hn, length_delimit]; omega
  have hCpn : Cp.length ≤ n := by simp [hn, length_delimit]
  -- The number of subsets and of symbol occurrences.
  have hCn : C.length ≤ n :=
    (Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hCp).trans hCpn
  have hNn : C.flatten.length ≤ n := by
    rw [List.length_flatten]
    exact (sum_le_of_decode List.length
      (fun b a hb => Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hb) hCp).trans
        hCpn
  have hDn : C.flatten.dedup.length ≤ n := (List.dedup_sublist _).length_le.trans hNn
  have hSn : ∀ S ∈ C, S.length ≤ n := fun S hS =>
    (List.sublist_flatten_of_mem hS).length_le.trans hNn
  -- Sizes of the numbers in the certificate.
  have hss : s.size ≤ n + 1 := by
    rw [← es, ← MetaMathlibExt.BinaryNatEncoding.length_encodeNat, ← normalizeNat_eq_encode_decode]
    exact (Cslib.Complexity.FramedCNF.length_normalizeNat_le sp).trans (by omega)
  have hsg : ∀ y, (g y).size ≤ n := fun y =>
    (Nat.size_le.mpr Nat.lt_two_pow_self).trans (hg y)
  have hslo : ∀ S, (lo S).size ≤ n := fun S =>
    (Nat.size_le.mpr Nat.lt_two_pow_self).trans (hlo S)
  -- The symbols and their values.
  have hX : (bitEncode C.flatten.dedup).length ≤ n * (2 * (n + 1) + 1) := by
    refine (Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le _ (n + 1)
      fun y hy => ?_).trans (Nat.mul_le_mul_right _ hDn)
    obtain ⟨S, hS, hyS⟩ := List.mem_flatten.mp (List.mem_dedup.mp hy)
    exact (Nat.size_le_size ((hw S hS).2 y hyS).le).trans hss
  have hG : (bitEncode (C.flatten.dedup.map g)).length ≤ n * (2 * n + 1) := by
    refine (Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le _ n
      fun v hv => ?_).trans ?_
    · obtain ⟨y, -, rfl⟩ := List.mem_map.mp hv
      exact hsg y
    · rw [List.length_map]
      exact Nat.mul_le_mul_right _ hDn
  -- The triples.
  have hL : (bitEncode (C.map fun S => (lo S, lo S + S.length, S.map g))).length ≤
      n * (2 * (6 * n + 2 + n * (2 * n + 1)) + 1) := by
    -- A list is encoded as the frames of the encodings of its entries.
    change ((((C.map fun S => (lo S, lo S + S.length, S.map g)).map bitEncode).map
      delimit).flatten).length ≤ _
    rw [List.length_flatten]
    simp only [List.map_map]
    refine (List.sum_le_length_nsmul _ (2 * (6 * n + 2 + n * (2 * n + 1)) + 1)
      fun k hk => ?_).trans ?_
    · obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hk
      simp only [Function.comp_apply, length_delimit]
      have hV : (bitEncode (S.map g)).length ≤ (S.map g).length * (2 * n + 1) :=
        Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le _ _ fun v hv => by
          obtain ⟨y, -, rfl⟩ := List.mem_map.mp hv
          exact hsg y
      rw [List.length_map] at hV
      have hVn : S.length * (2 * n + 1) ≤ n * (2 * n + 1) := Nat.mul_le_mul_right _ (hSn S hS)
      have he : (lo S + S.length).size ≤ 2 * n :=
        (Nat.size_le.mpr Nat.lt_two_pow_self).trans
          (by have := hlo S; have := hSn S hS; omega)
      have hl := hslo S
      change 2 * (delimit (bitEncode (lo S)) ++ (delimit (bitEncode (lo S + S.length)) ++
        bitEncode (S.map g))).length + 1 ≤ _
      simp only [List.length_append, length_delimit,
        MetaMathlibExt.BinaryNatEncoding.length_bitEncode]
      omega
    · rw [List.length_map, smul_eq_mul]
      exact Nat.mul_le_mul_right _ hCn
  change (delimit (bitEncode C.flatten.dedup) ++ (delimit (bitEncode (C.flatten.dedup.map g)) ++
    bitEncode (C.map fun S => (lo S, lo S + S.length, S.map g)))).length ≤ _
  simp only [List.length_append, length_delimit]
  nlinarith

/-- **2-DIMENSIONAL CONSECUTIVE SETS belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem twoDimensionalConsecutiveSets_mem_NP :
    twoDimensionalConsecutiveSetsDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 30 * (Polynomial.X + 1) ^ 3,
    verifyOf TwoDimensionalConsecutiveSetsInstance Certificate checkRaw,
    polyVerifyOf
      (polyDecodable_prod polyDecodable_nat (polyDecodable_list (polyDecodable_list
        polyDecodable_nat)))
      (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
        (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
          (polyDecodable_list (polyDecodable_prod polyDecodable_nat
            (polyDecodable_prod polyDecodable_nat (polyDecodable_list polyDecodable_nat))))))
      polyCheckRaw, fun x => ?_⟩
  cases hx : bitDecode (α := TwoDimensionalConsecutiveSetsInstance) x with
  | none =>
    simp [twoDimensionalConsecutiveSetsDec, hx, verifyOf]
  | some i =>
    simp only [twoDimensionalConsecutiveSetsDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, g, hg⟩
      obtain ⟨g', lo, hg', hlo, hfeas⟩ := exists_small (fun S hS => (hw S hS).1) hg
      have hN : i.2.flatten.length ≤ x.length := by
        obtain ⟨s, C⟩ := i
        obtain ⟨sp, Cp, rfl, -, hCp⟩ :=
          Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
        rw [List.length_flatten]
        refine (sum_le_of_decode List.length
          (fun b a hb => Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hb)
            hCp).trans ?_
        simp [length_delimit]
      refine ⟨bitEncode (certificateOf i.2 g' lo), ?_, ?_⟩
      · simpa using length_certificateOf_le hx hw (fun y => (hg' y).trans hN)
          (fun S => (hlo S).trans hN)
      · simp only [verifyOf, hx, bitDecode_bitEncode, Option.isSome_some, Bool.true_and,
          checkRaw_eq hx (bitDecode_bitEncode _)]
        exact check_complete hw hfeas
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verifyOf, hw] at hv
      | some c =>
        simp only [verifyOf, hx, hw, Option.isSome_some, Bool.true_and, checkRaw_eq hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.TwoDimensionalConsecutiveSets

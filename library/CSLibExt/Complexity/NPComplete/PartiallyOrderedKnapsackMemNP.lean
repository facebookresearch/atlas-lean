/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PartiallyOrderedKnapsackDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Algebra.BigOperators.Fin

/-!
# PARTIALLY ORDERED KNAPSACK belongs to NP

The certificate of a set `U'` of elements is its mask, with one bit per element, true at the
elements of `U'`, followed by the total size `P` and the total value `T` of `U'`. The check
`check i c` reads a mask of any length: a missing bit counts as false, and the bits past the last
element are ignored. It asks that the instance is well formed (the order pairs name elements, no
pair is `(a, a)`, the listed relation is transitive, and the sizes, the values, `B` and `K` are
positive), that `U'` contains `uₐ` whenever it contains `u_b`, for each order pair `(a, b)`, that
the sizes and the values of the elements of `U'` sum to `P` and `T`, and that `P ≤ B` and `K ≤ T`.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance with a
  feasible `U'`, and a well-formed instance with a feasible `U'` passes the certificate of `U'`,
  which has at most `12 |x| + 2` bits on an encoding `x` (`length_certificateOf_le_of_decode`).
* `verify`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop`. The two sums are checked by the
  SUBSET-SUM verifier `Cslib.Complexity.Karp.SSVerify.ssCheck`, on the SUBSET-SUM instance whose
  numbers are the sizes (or the values) and whose target is `P` (or `T`), with the mask choosing
  the numbers. `checkRaw_eq` relates it to `check`.
* `partiallyOrderedKnapsack_mem_NP`: PARTIALLY ORDERED KNAPSACK belongs to NP.

The layout of the check, of its raw form and of the proofs follows
`CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`: `check`, `certificateOf`,
`check_sound`, `check_complete`, `checkRaw`, `verify`, `checkRaw_eq`, `polyCheckRaw`, `polyVerify`
and `length_certificateOf_le_of_decode` have the roles of its private declarations of the same
names, and their proofs take the same steps. Comments name the private declarations, of that module
or of others, that declarations here adapt. The glue lemmas on decoded lists and on sizes of sums
are private: sibling NP-membership proofs carry the same glue, and keeping it private lets
maintainers fold the copies into one shared lemma later.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PartiallyOrderedKnapsack

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
  (scan unframeBits polyAppend polyDelimit polyPair polyBlocks unframeBits_encode)
open Cslib.Complexity.Karp.SSVerify (pick ssCheck)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### The check on decoded instances -/

/-- The certificate: the mask of the chosen elements, their total size and their total value. -/
private abbrev Certificate := List Bool × ℕ × ℕ

/-- An order pair names two of the `n` elements. -/
private def pairOk (n : ℕ) (p : ℕ × ℕ) : Bool := decide (p.1 < n) && decide (p.2 < n)

/-- The order pairs `o` list `(p.1, q.2)` when `p.2 = q.1`. -/
private def transOk (o : List (ℕ × ℕ)) (p q : ℕ × ℕ) : Bool :=
  !decide (p.2 = q.1) || o.any fun r => decide (r.1 = p.1) && decide (r.2 = q.2)

/-- The mask `m` keeps `p.1` when it keeps `p.2`. -/
private def closedOk (m : List Bool) (p : ℕ × ℕ) : Bool := !m.getD p.2 false || m.getD p.1 false

/-- The check of a certificate against a decoded instance. -/
private def check (i : PartiallyOrderedKnapsackInstance) (c : Certificate) : Bool :=
  i.2.1.all (pairOk i.1.length) && i.2.1.all (fun p => !decide (p.1 = p.2)) &&
    i.2.1.all (fun p => i.2.1.all (transOk i.2.1 p)) &&
    i.1.all (fun u => !decide (u.1 = 0) && !decide (u.2 = 0)) &&
    !decide (i.2.2.1 = 0) && !decide (i.2.2.2 = 0) && i.2.1.all (closedOk c.1) &&
    decide ((pick (i.1.map Prod.fst) c.1).sum = c.2.1) &&
    decide ((pick (i.1.map Prod.snd) c.1).sum = c.2.2) &&
    !decide (i.2.2.1 < c.2.1) && !decide (c.2.2 < i.2.2.2)

/-- The numbers that a mask `m` chooses from the list `items.map f` sum to the sum of `f` over the
elements `u` with `m.getD u false = true`. -/
private theorem sum_pick_map (f : ℕ × ℕ → ℕ) :
    ∀ (items : List (ℕ × ℕ)) (m : List Bool), (pick (items.map f) m).sum =
      ∑ u ∈ Finset.univ.filter (fun u : Fin items.length => m.getD u false = true),
        f (items.get u)
  | [], m => by simp [pick]
  | a :: items, m => by
    rw [Finset.sum_filter]
    change _ = ∑ u : Fin (items.length + 1),
      if m.getD u false = true then f ((a :: items).get u) else 0
    rw [Fin.sum_univ_succ]
    have ih := sum_pick_map f items m.tail
    rw [Finset.sum_filter] at ih
    cases m with
    | nil => simp_all [pick]
    | cons b m => cases b <;> simp_all [pick]

/-- **Soundness.** A passing certificate gives a well-formed instance with a feasible set. -/
private theorem check_sound {i : PartiallyOrderedKnapsackInstance} {c : Certificate}
    (h : check i c = true) : WellFormed i ∧ PartiallyOrderedKnapsackFeasible i := by
  obtain ⟨items, o, B, K⟩ := i
  obtain ⟨m, P, T⟩ := c
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, List.all_eq_true, not_lt] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hrange, hirr⟩, htrans⟩, hpos⟩, hB⟩, hK⟩, hclosed⟩, hP⟩, hT⟩, hPB⟩, hKT⟩ := h
  have hstrict : IsStrictOrder (Fin items.length) (Precedes (items, o, B, K)) :=
    { irrefl := fun a ha => hirr _ ha rfl
      trans := fun a b c hab hbc => by
        have := htrans _ hab _ hbc
        simp only [transOk, decide_true, Bool.not_true, Bool.false_or, List.any_eq_true,
          Bool.and_eq_true, decide_eq_true_eq] at this
        obtain ⟨r, hr, h₁, h₂⟩ := this
        have hr' : r = ((a : ℕ), (c : ℕ)) := Prod.ext h₁ h₂
        change ((a : ℕ), (c : ℕ)) ∈ o
        rw [← hr']
        exact hr }
  refine ⟨⟨fun p hp => ?_, hstrict, fun u hu => ?_, Nat.pos_of_ne_zero hB,
    Nat.pos_of_ne_zero hK⟩, ?_⟩
  · simpa [pairOk] using hrange p hp
  · exact ⟨Nat.pos_of_ne_zero (hpos u hu).1, Nat.pos_of_ne_zero (hpos u hu).2⟩
  · refine ⟨Finset.univ.filter fun u : Fin items.length => m.getD u false = true,
      fun u hu u' hu' => ?_, ?_, ?_⟩
    · have := hclosed _ hu'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      simp only [closedOk, Bool.or_eq_true, Bool.not_eq_true'] at this
      rcases this with h | h
      · rw [hu] at h
        exact absurd h (by decide)
      · exact h
    · rw [← hP] at hPB
      simpa [sum_pick_map, size] using hPB
    · rw [← hT] at hKT
      simpa [sum_pick_map, value] using hKT

/-- The certificate of a set `S` of elements: its mask, its total size and its total value. -/
private def certificateOf (i : PartiallyOrderedKnapsackInstance) (S : Finset (Fin i.1.length)) :
    Certificate :=
  (List.ofFn fun u => decide (u ∈ S), ∑ u ∈ S, size i u, ∑ u ∈ S, value i u)

private theorem getD_ofFn_mem {n : ℕ} (S : Finset (Fin n)) (u : Fin n) :
    (List.ofFn fun v => decide (v ∈ S)).getD u false = decide (u ∈ S) := by
  simp [List.getD_eq_getElem?_getD]

private theorem filter_getD_ofFn {n : ℕ} (S : Finset (Fin n)) :
    Finset.univ.filter (fun u : Fin n => (List.ofFn fun v => decide (v ∈ S)).getD u false = true) =
      S := by
  ext u
  simp

/-- **Completeness.** A well-formed instance with a feasible set `S` passes the certificate of
`S`. -/
private theorem check_complete {i : PartiallyOrderedKnapsackInstance} (hw : WellFormed i)
    {S : Finset (Fin i.1.length)} (hS : ∀ u ∈ S, ∀ u', Precedes i u' u → u' ∈ S)
    (hB : ∑ u ∈ S, size i u ≤ i.2.2.1) (hK : i.2.2.2 ≤ ∑ u ∈ S, value i u) :
    check i (certificateOf i S) = true := by
  obtain ⟨items, o, B, K⟩ := i
  obtain ⟨hrange, hstrict, hpos, hB0, hK0⟩ := hw
  dsimp only [check, certificateOf] at hB hK hrange hpos hB0 hK0 ⊢
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
    List.all_eq_true, not_lt]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, hB0.ne'⟩, hK0.ne'⟩, ?_⟩, ?_⟩, ?_⟩, hB⟩, hK⟩
  · intro p hp
    simpa [pairOk] using hrange p hp
  · rintro ⟨a, b⟩ hp (rfl : a = b)
    exact hstrict.irrefl ⟨a, (hrange _ hp).1⟩ hp
  · rintro ⟨a, b⟩ hp ⟨b', d⟩ hq
    simp only [transOk, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    by_cases hbb : b = b'
    · subst hbb
      right
      have hp' := hrange _ hp
      have hq' := hrange _ hq
      exact ⟨(a, d), hstrict.trans ⟨a, hp'.1⟩ ⟨b, hp'.2⟩ ⟨d, hq'.2⟩ hp hq, rfl, rfl⟩
    · exact Or.inl hbb
  · intro u hu
    exact ⟨(hpos u hu).1.ne', (hpos u hu).2.ne'⟩
  · rintro ⟨a, b⟩ hp
    have h := hrange _ hp
    have e₁ := getD_ofFn_mem S ⟨a, h.1⟩
    have e₂ := getD_ofFn_mem S ⟨b, h.2⟩
    simp only [closedOk, e₁, e₂, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq]
    by_cases h₂ : (⟨b, h.2⟩ : Fin items.length) ∈ S
    · exact Or.inr (hS _ h₂ _ hp)
    · exact Or.inl h₂
  · rw [sum_pick_map, filter_getD_ofFn]
    rfl
  · rw [sum_pick_map, filter_getD_ofFn]
    rfl

/-! ### The check on raw bit strings -/

/-- An order pair `p` naming two elements of the raw list `I` of elements, read on
`delimit I ++ p`. -/
private def pairOkRaw (I p : List Bool) : Bool :=
  frameLt (firstFrame p) I && frameLt (afterFrame p) I

/-- An order pair `p` that is not of the form `(a, a)`, read on `delimit c ++ p` for any `c`. -/
private def irreflRaw (_ p : List Bool) : Bool :=
  !decide (decodeNat (firstFrame p) = decodeNat (afterFrame p))

-- Adapted from the private `pairEqRaw` of
-- `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
/-- A pair `r` equal to the pair `k`, read on `delimit k ++ r`. -/
private def pairEqRaw (k r : List Bool) : Bool :=
  decide (decodeNat (firstFrame r) = decodeNat (firstFrame k)) &&
    decide (decodeNat (afterFrame r) = decodeNat (afterFrame k))

/-- For pairs `p = (a, b)` and `q = (b', d)`, the pairs `O` list `(a, d)` when `b = b'`, read on
`delimit (delimit O ++ p) ++ q`. -/
private def transOkRaw (c q : List Bool) : Bool :=
  !decide (decodeNat (afterFrame (afterFrame c)) = decodeNat (firstFrame q)) ||
    anyF pairEqRaw (delimit (firstFrame (afterFrame c)) ++ afterFrame q) (firstFrame c)

/-- The transitivity check of one pair `p` against every pair of `O`, read on `delimit O ++ p`. -/
private def transRowRaw (O p : List Bool) : Bool := allF transOkRaw (delimit O ++ p) O

/-- An element `u` of positive size and value, read on `delimit c ++ u` for any `c`. -/
private def posRaw (_ u : List Bool) : Bool := !(firstFrame u).isEmpty && !(afterFrame u).isEmpty

/-- The raw mask `M` keeps `uₐ` when it keeps `u_b`, for the pair `p = (a, b)`, read on
`delimit M ++ p`. -/
private def closedRaw (M p : List Bool) : Bool :=
  !(frameAt (afterFrame p) M).headD false || (frameAt (firstFrame p) M).headD false

-- Adapted from the private `natStep`, `natFinish`, `scan_nat_aux` and `scan_nat` of
-- `CSLibExt.Complexity.NPComplete.KAnonymityMemNP`, which become `numStep`, `numFinish`,
-- `scan_numStep_after` and `scan_numStep`, with the frame splitter of `firstFrame` and
-- `afterFrame`, the private `cutStep` of
-- `CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop`, run alongside the copy;
-- `scan_numStep_frame` and `scan_numStep_after` also follow that module's private
-- `scan_cut_delimit`, `scan_cut_none` and `scan_cut_none'`.
/-- One step of the scan that copies the first field (`left`) or the second field of a pair
`delimit a ++ b`: the first state component follows the frame as `firstFrame` does, and the
second is the last bit copied. -/
private def numStep (left : Bool) :
    Option Bool × Option Bool → Bool → (Option Bool × Option Bool) × List Bool
  | (none, l), b => if left then ((none, l), []) else ((none, some b), [b])
  | (some false, l), b => ((if b then some true else none, l), [])
  | (some true, l), b => if left then ((some false, some b), [b]) else ((some false, l), [])

/-- The last output of the scan: `true` after a last copied bit `false`, which makes the copy the
canonical binary form of the number it denotes. -/
private def numFinish (q : Option Bool × Option Bool) : List Bool :=
  if q.2 = some false then [true] else []

private theorem scan_numStep_after (left : Bool) (r : List Bool) (l : Option Bool) :
    scan (numStep left) numFinish (none, l) r =
      (if left then [] else r) ++ numFinish (none, if left then l else r.getLast?.or l) := by
  induction r generalizing l with
  | nil => cases left <;> rfl
  | cons b r ih =>
    cases left with
    | true => simpa [scan, numStep] using ih l
    | false =>
      simp only [scan, numStep, ih, Bool.false_eq_true, ite_false, List.cons_append]
      cases r <;> simp [List.getLast?_cons]

private theorem scan_numStep_frame (left : Bool) (a r : List Bool) (l : Option Bool) :
    scan (numStep left) numFinish (some false, l) (delimit a ++ r) =
      (if left then a else []) ++
        scan (numStep left) numFinish (none, if left then a.getLast?.or l else l) r := by
  induction a generalizing l with
  | nil => cases left <;> simp [delimit, scan, numStep]
  | cons b a ih =>
    cases left with
    | true =>
      simp only [delimit, List.cons_append, scan, numStep, ite_true, List.nil_append, ih]
      cases a <;> simp [List.getLast?_cons]
    | false => simpa [delimit, scan, numStep] using ih l

/-- On a pair `delimit a ++ b`, the scan writes the canonical binary form of the number that the
first field (`left`) or the second field denotes. -/
private theorem scan_numStep (left : Bool) (a b : List Bool) :
    scan (numStep left) numFinish (some false, none) (delimit a ++ b) =
      Cslib.Complexity.FramedCNF.normalizeNat (if left then a else b) := by
  rw [scan_numStep_frame, scan_numStep_after]
  cases left <;> simp only [Cslib.Complexity.FramedCNF.normalizeNat, numFinish, ite_true,
    Bool.false_eq_true, ite_false, List.nil_append, Option.or_none] <;> split_ifs <;> simp

/-- The sizes of the elements of a raw list of elements, each as a frame in canonical binary. -/
private def sizesRaw : List Bool → List Bool :=
  Cslib.Complexity.PolynomialEncoding.FrameMap.frameMap (numStep true) numFinish (some false, none)

/-- The values of the elements of a raw list of elements, each as a frame in canonical binary. -/
private def valuesRaw : List Bool → List Bool :=
  Cslib.Complexity.PolynomialEncoding.FrameMap.frameMap (numStep false) numFinish (some false, none)

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  allF pairOkRaw (firstFrame x) (firstFrame (afterFrame x)) &&
    allF irreflRaw [] (firstFrame (afterFrame x)) &&
    allF transRowRaw (firstFrame (afterFrame x)) (firstFrame (afterFrame x)) &&
    allF posRaw [] (firstFrame x) &&
    !(firstFrame (afterFrame (afterFrame x))).isEmpty &&
    !(afterFrame (afterFrame (afterFrame x))).isEmpty &&
    allF closedRaw (firstFrame w) (firstFrame (afterFrame x)) &&
    ssCheck (delimit (Cslib.Complexity.FramedCNF.normalizeNat (firstFrame (afterFrame w))) ++
      sizesRaw (firstFrame x)) (unframeBits (firstFrame w)) &&
    ssCheck (delimit (Cslib.Complexity.FramedCNF.normalizeNat (afterFrame (afterFrame w))) ++
      valuesRaw (firstFrame x)) (unframeBits (firstFrame w)) &&
    !decide (decodeNat (firstFrame (afterFrame (afterFrame x))) <
      decodeNat (firstFrame (afterFrame w))) &&
    !decide (decodeNat (afterFrame (afterFrame w)) <
      decodeNat (afterFrame (afterFrame (afterFrame x))))

/-- **The verifier.** The instance and the certificate decode, and the check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := PartiallyOrderedKnapsackInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

/-! ### The raw check reads the decoded instance -/

-- A decoded list is a sequence of frames whose payloads decode to its entries. Adapted from the
-- private `blocks_of_decode` of `CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop`.
private theorem frames_of_decode {α : Type} [BitstringEncoding α] {x : List Bool} {as : List α}
    (h : bitDecode (α := List α) x = some as) :
    ∃ bs, undelimitBlocks x = some bs ∧ x = (bs.map delimit).flatten ∧
      List.Forall₂ (fun b a => bitDecode (α := α) b = some a) bs as := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some as at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨bs, hb, Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb,
    List.mapM_eq_some_iff_forall₂.mp hm⟩

-- A decoded list of bits is the sequence of the one-bit frames of its bits.
private theorem undelimitBlocks_of_decode_bits {M m : List Bool}
    (h : bitDecode (α := List Bool) M = some m) :
    undelimitBlocks M = some (m.map fun b => [b]) ∧
      M = ((m.map fun b => [b]).map delimit).flatten := by
  obtain ⟨bs, hb, rfl, hf⟩ := frames_of_decode h
  have e : bs = m.map fun b => [b] := by
    clear hb h
    induction hf with
    | nil => rfl
    | cons hba _ ih => simp [bool_eq_of_decode hba, ih]
  subst e
  exact ⟨hb, rfl⟩

private theorem unframeBits_of_decode {M m : List Bool}
    (h : bitDecode (α := List Bool) M = some m) : unframeBits M = m := by
  obtain ⟨-, rfl⟩ := undelimitBlocks_of_decode_bits h
  exact unframeBits_encode m

private theorem headD_frameAt_of_decode {M m : List Bool}
    (h : bitDecode (α := List Bool) M = some m) (j : List Bool) :
    (frameAt j M).headD false = m.getD (decodeNat j) false := by
  simp only [frameAt, (undelimitBlocks_of_decode_bits h).1, List.getD_eq_getElem?_getD,
    List.getElem?_map]
  cases m[decodeNat j]? <;> rfl

/-- On a decoded list of elements, the scan writes the SUBSET-SUM blocks of their sizes
(`left`) or of their values. -/
private theorem numsRaw_eq (left : Bool) {I : List Bool} {items : List (ℕ × ℕ)}
    (h : bitDecode I = some items) :
    Cslib.Complexity.PolynomialEncoding.FrameMap.frameMap (numStep left) numFinish
        (some false, none) I =
      (items.map fun u => if left then u.1 else u.2).flatMap fun a => delimit (encodeNat a) := by
  obtain ⟨bs, -, rfl, hf⟩ := frames_of_decode h
  clear h
  rw [Cslib.Complexity.PolynomialEncoding.FrameMap.frameMap_frames]
  induction hf with
  | nil => rfl
  | @cons b u bs us hba _ ih =>
    obtain ⟨p, r, rfl, hp, hr⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hba
    have ep : decodeNat p = u.1 := Option.some.inj hp
    have er : decodeNat r = u.2 := Option.some.inj hr
    simp only [List.map_cons, List.flatten_cons, List.flatMap_cons, ih, scan_numStep,
      Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    cases left <;> simp [ep, er]

private theorem ssCheck_encodeSS (as : List ℕ) (t : ℕ) (w : List Bool) :
    ssCheck (Cslib.Complexity.Karp.encodeSS as t) w = decide ((pick as w).sum = t) := by
  rw [Bool.eq_iff_iff, Cslib.Complexity.Karp.SSVerify.ssCheck_encode, decide_eq_true_iff]

private theorem decodeNat_pair {r : List Bool} {p : ℕ × ℕ} (h : bitDecode r = some p) :
    decodeNat (firstFrame r) = p.1 ∧ decodeNat (afterFrame r) = p.2 := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields (a := p.1) (b := p.2) h
  exact ⟨Option.some.inj h₁, Option.some.inj h₂⟩

private theorem isEmpty_eq_decide (p : List Bool) : p.isEmpty = decide (decodeNat p = 0) := by
  cases p <;> simp [decodeNat_eq_zero_iff]

private theorem transRowRaw_eq {O r : List Bool} {o : List (ℕ × ℕ)} {p : ℕ × ℕ}
    (hO : bitDecode O = some o) (hr : bitDecode r = some p) :
    transRowRaw O r = o.all (transOk o p) := by
  obtain ⟨hp₁, hp₂⟩ := decodeNat_pair hr
  rw [transRowRaw, allF_decode hO (Q := transOk o p) fun r' q hr' => ?_]
  obtain ⟨hq₁, hq₂⟩ := decodeNat_pair hr'
  simp only [transOkRaw, firstFrame_delimit, afterFrame_delimit, transOk, hp₂, hq₁]
  rw [anyF_decode hO (Q := fun s => decide (s.1 = p.1) && decide (s.2 = q.2)) fun r'' s hs => by
    obtain ⟨hs₁, hs₂⟩ := decodeNat_pair hs
    simp only [pairEqRaw, firstFrame_delimit, afterFrame_delimit, hs₁, hs₂, hp₁, hq₂]]

-- Proved like the private `checkRaw_eq` of
-- `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : PartiallyOrderedKnapsackInstance}
    {c : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    checkRaw x w = check i c := by
  obtain ⟨items, o, B, K⟩ := i
  obtain ⟨m, P, T⟩ := c
  obtain ⟨hI, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hO, hx₂⟩ := decode_pair_fields hx₁
  obtain ⟨hB, hK⟩ := decode_pair_fields hx₂
  obtain ⟨hM, hw₁⟩ := decode_pair_fields hw
  obtain ⟨hP, hT⟩ := decode_pair_fields hw₁
  have eB : decodeNat (firstFrame (afterFrame (afterFrame x))) = B := Option.some.inj hB
  have eK : decodeNat (afterFrame (afterFrame (afterFrame x))) = K := Option.some.inj hK
  have eP : decodeNat (firstFrame (afterFrame w)) = P := Option.some.inj hP
  have eT : decodeNat (afterFrame (afterFrame w)) = T := Option.some.inj hT
  simp only [checkRaw, check]
  rw [allF_decode hO (Q := pairOk items.length) fun r p hr => by
      simp only [pairOkRaw, pairOk, frameLt_decode hI, (decodeNat_pair hr).1,
        (decodeNat_pair hr).2],
    allF_decode hO (Q := fun p => !decide (p.1 = p.2)) fun r p hr => by
      simp only [irreflRaw, (decodeNat_pair hr).1, (decodeNat_pair hr).2],
    allF_decode hO (Q := fun p => o.all (transOk o p)) fun r p hr => transRowRaw_eq hO hr,
    allF_decode hI (Q := fun u => !decide (u.1 = 0) && !decide (u.2 = 0)) fun r u hr => by
      simp only [posRaw, isEmpty_eq_decide, (decodeNat_pair hr).1, (decodeNat_pair hr).2],
    allF_decode hO (Q := closedOk m) fun r p hr => by
      simp only [closedRaw, closedOk, headD_frameAt_of_decode hM, (decodeNat_pair hr).1,
        (decodeNat_pair hr).2],
    unframeBits_of_decode hM, sizesRaw, valuesRaw, numsRaw_eq true hI, numsRaw_eq false hI,
    Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
    Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, eP, eT, isEmpty_eq_decide,
    isEmpty_eq_decide, eB, eK]
  simp only [ite_true, Bool.false_eq_true, ite_false]
  rw [← Cslib.Complexity.Karp.encodeSS, ← Cslib.Complexity.Karp.encodeSS, ssCheck_encodeSS,
    ssCheck_encodeSS]

-- The next three lemmas are adapted from the private lemmas of the same names of
-- `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
private theorem verify_of_decode {x w : List Bool} {i : PartiallyOrderedKnapsackInstance}
    {c : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    verify (x, w) = check i c := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

private theorem verify_of_decode_none_left {x : List Bool}
    (hx : bitDecode (α := PartiallyOrderedKnapsackInstance) x = none) (w : List Bool) :
    verify (x, w) = false := by
  simp [verify, hx]

private theorem verify_of_decode_none_right {w : List Bool}
    (hw : bitDecode (α := Certificate) w = none) (x : List Bool) : verify (x, w) = false := by
  simp [verify, hw]

/-! ### The verifier is polynomial-time -/

-- Built like the private `polyCheckRaw` of
-- `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hPair : IsPolyTime fun s => pairOkRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyFrameLt (hA.comp hF) hF) (polyFrameLt (hA.comp hA) hF)
  have hIrr : IsPolyTime fun s => irreflRaw (firstFrame s) (afterFrame s) :=
    polyNotB (polyNatEq (hA.comp hF) (hA.comp hA))
  have hEq : IsPolyTime fun s => pairEqRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq (hA.comp hF) (hF.comp hF)) (polyNatEq (hA.comp hA) (hF.comp hA))
  have hTrans : IsPolyTime fun s => transOkRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNotB (polyNatEq ((hF.comp hA).comp hA) (hA.comp hF)))
      (polyAnyF hEq (polyPack ((hF.comp hA).comp hF) (hA.comp hA)) (hF.comp hF))
  have hRow : IsPolyTime fun s => transRowRaw (firstFrame s) (afterFrame s) :=
    polyAllF hTrans (polyPack hF hA) hF
  have hPos : IsPolyTime fun s => posRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNotB ((hA.comp hF).comp polyIsEmpty))
      (polyNotB ((hA.comp hA).comp polyIsEmpty))
  have hClosed : IsPolyTime fun s => closedRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNotB (polyHead (polyFrameAt (hA.comp hA) hF)))
      (polyHead (polyFrameAt (hA.comp hF) hF))
  have hnil := MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst []
  have hn := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hI := hX.comp hF
  have hO := (hX.comp hA).comp hF
  have hBp := ((hX.comp hA).comp hA).comp hF
  have hKp := ((hX.comp hA).comp hA).comp hA
  have hM := hW.comp hF
  have hPp := (hW.comp hA).comp hF
  have hTp := (hW.comp hA).comp hA
  have hsizes : IsPolyTime fun s => sizesRaw (firstFrame (X s)) :=
    hI.comp (Cslib.Complexity.PolynomialEncoding.FrameMap.polyFrameMap _ _ _)
  have hvalues : IsPolyTime fun s => valuesRaw (firstFrame (X s)) :=
    hI.comp (Cslib.Complexity.PolynomialEncoding.FrameMap.polyFrameMap _ _ _)
  have hss₁ := (polyPair (polyAppend ((hPp.comp hn).comp polyDelimit) hsizes) (hM.comp hu)).comp
    Cslib.Complexity.Karp.isPolyTime_ssCheck
  have hss₂ := (polyPair (polyAppend ((hTp.comp hn).comp polyDelimit) hvalues) (hM.comp hu)).comp
    Cslib.Complexity.Karp.isPolyTime_ssCheck
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      (polyAllF hPair hI hO) (polyAllF hIrr hnil hO)) (polyAllF hRow hO hO))
      (polyAllF hPos hnil hI)) (polyNotB (hBp.comp polyIsEmpty)))
      (polyNotB (hKp.comp polyIsEmpty))) (polyAllF hClosed hM hO)) hss₁) hss₂)
      (polyNotB (polyNatLt hBp hPp))) (polyNotB (polyNatLt hTp hKp))

-- Adapted from the private `polyVerify` of
-- `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hpairs : PolyDecodable (List (ℕ × ℕ)) :=
    polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have hnats : PolyDecodable (ℕ × ℕ) := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hinst : PolyDecodable PartiallyOrderedKnapsackInstance :=
    polyDecodable_prod hpairs (polyDecodable_prod hpairs hnats)
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list polyDecodable_bool) hnats
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify]

/-! ### The certificate is short -/

-- Adapted from the private `size_add_le` of
-- `CSLibExt.Complexity.NPComplete.EnvyFreeAllocation.Membership`.
private theorem size_add_le (a b : ℕ) : (a + b).size ≤ a.size + b.size + 1 := by
  rw [Nat.size_le, pow_succ]
  have ha := Nat.lt_size_self a
  have hb := Nat.lt_size_self b
  have h₁ : 2 ^ a.size ≤ 2 ^ (a.size + b.size) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h₂ : 2 ^ b.size ≤ 2 ^ (a.size + b.size) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

-- Follows the induction of the private `size_sum_le` of
-- `CSLibExt.Complexity.NPComplete.EnvyFreeAllocation.Membership`, for a different bound.
private theorem size_sum_le (l : List ℕ) : l.sum.size ≤ (l.map fun a => a.size + 1).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have := size_add_le a l.sum
    simp only [List.sum_cons, List.map_cons]
    omega

-- Adapted from the private `size_decodeNat_le` of
-- `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
private theorem size_decodeNat_le (p : List Bool) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat,
    ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p

/-- **The certificate is short.** The certificate of a set of elements of an instance decoded from
`x` has at most `12 |x| + 2` bits. -/
private theorem length_certificateOf_le_of_decode {x : List Bool}
    {i : PartiallyOrderedKnapsackInstance} (hx : bitDecode x = some i)
    (S : Finset (Fin i.1.length)) :
    (bitEncode (certificateOf i S)).length ≤ 12 * x.length + 2 := by
  obtain ⟨items, o, B, K⟩ := i
  obtain ⟨Ip, r, rfl, hIp, -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  have hpair (b : List Bool) (u : ℕ × ℕ) (hb : bitDecode b = some u) :
      1 ≤ b.length ∧ u.1.size ≤ b.length ∧ u.2.size ≤ b.length := by
    obtain ⟨p, q, rfl, hp, hq⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hb
    have h₁ := size_decodeNat_le p
    have h₂ := size_decodeNat_le q
    rw [show decodeNat p = u.1 from Option.some.inj hp] at h₁
    rw [show decodeNat q = u.2 from Option.some.inj hq] at h₂
    simp only [List.length_append, length_delimit]
    omega
  have hn := sum_le_of_decode (fun _ => 1) (fun b u hb => (hpair b u hb).1) hIp
  have hs := sum_le_of_decode (fun u => u.1.size) (fun b u hb => (hpair b u hb).2.1) hIp
  have hv := sum_le_of_decode (fun u => u.2.size) (fun b u hb => (hpair b u hb).2.2) hIp
  have hlen : (items.map fun _ => 1).sum = items.length := by simp
  have hsub (f : ℕ × ℕ → ℕ) (g : Fin (items, o, B, K).1.length → ℕ)
      (hg : ∀ u, g u = f (items.get u)) :
      (∑ u ∈ S, g u).size ≤ (items.map fun u => (f u).size).sum + items.length := by
    have e : ∑ u ∈ S, g u = (pick (items.map f) (List.ofFn fun u => decide (u ∈ S))).sum := by
      rw [sum_pick_map, filter_getD_ofFn]
      exact Finset.sum_congr rfl fun u _ => hg u
    have h₁ : ∑ u ∈ S, g u ≤ (items.map f).sum := by
      rw [e]
      exact (Cslib.Complexity.Karp.SSVerify.pick_sublist _ _).sum_le_sum fun _ _ => Nat.zero_le _
    have h₂ := size_sum_le (items.map f)
    simp only [List.map_map, Function.comp_def, List.sum_map_add] at h₂
    have h₃ := Nat.size_le_size h₁
    omega
  have hP := hsub Prod.fst (size (items, o, B, K)) fun _ => rfl
  have hT := hsub Prod.snd (value (items, o, B, K)) fun _ => rfl
  have he : ∀ (a : List Bool) (b c : ℕ),
      bitEncode (a, b, c) = delimit (bitEncode a) ++ (delimit (bitEncode b) ++ bitEncode c) :=
    fun _ _ _ => rfl
  simp only [certificateOf, he, List.length_append, length_delimit, length_bitEncode_bits,
    List.length_ofFn, BinaryNatEncoding.length_bitEncode]
  generalize ∑ u ∈ S, size (items, o, B, K) u = P at hP ⊢
  generalize ∑ u ∈ S, value (items, o, B, K) u = T at hT ⊢
  omega

-- The proof follows the proof of `conjunctiveBooleanQuery_mem_NP` in
-- `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
/-- **PARTIALLY ORDERED KNAPSACK belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem partiallyOrderedKnapsack_mem_NP :
    partiallyOrderedKnapsackDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 12 * Polynomial.X + Polynomial.C 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := PartiallyOrderedKnapsackInstance) x with
  | none =>
    simp [partiallyOrderedKnapsackDec, hx, verify_of_decode_none_left hx]
  | some i =>
    simp only [partiallyOrderedKnapsackDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, S, hS, hB, hK⟩
      refine ⟨bitEncode (certificateOf i S), ?_, ?_⟩
      · simpa using length_certificateOf_le_of_decode hx S
      · rw [verify_of_decode hx (bitDecode_bitEncode _)]
        exact check_complete hw hS hB hK
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify_of_decode_none_right hw] at hv
      | some c =>
        rw [verify_of_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.PartiallyOrderedKnapsack

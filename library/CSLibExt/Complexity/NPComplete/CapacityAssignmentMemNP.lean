/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CapacityAssignmentDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.SSVerifierSum

/-!
# CAPACITY ASSIGNMENT belongs to NP

A certificate for an instance `(M, rows, K, J)` is a triple `(T, s₁, s₂)`: a list `T` of pairs
`(g, d)`, one per link, the cost and the delay penalty of the capacity chosen for that link, and
two numbers `s₁` and `s₂`, the unused parts of the two bounds. The check `check i (T, s₁, s₂)`
asks that the instance is well formed, that `T` has one pair per link and each pair occurs in the
row of its link, that the costs in `T` and `s₁` add up to `K`, and that the delay penalties in `T`
and `s₂` add up to `J`.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed, feasible instance
  (each link takes the first position of its pair in its row), and a well-formed instance with an
  assignment `σ` whose total cost is at most `K` and whose total delay penalty is at most `J`
  passes the certificate of `σ`, which has at most `7 |x|` bits on an encoding `x`
  (`length_certificateOf_le`).
* `verify`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop` (`polyVerify`). Repeated capacities are
  found by the frame-multiplicity check `Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck`
  after every binary payload is made canonical, so that equal numbers give equal frames; the two
  sums are checked by the SUBSET-SUM verifier `Cslib.Complexity.Karp.SSVerify.ssCheck` with every
  number selected; `checkRaw_eq` relates the raw check to `check`.
* `capacityAssignment_mem_NP`: CAPACITY ASSIGNMENT belongs to NP.
-/

-- The layout of the proof (a check on decoded instances, `check_sound`, `check_complete`, the
-- check on raw bit strings with the loops of `FrameLoop`, `checkRaw_eq`, `polyCheckRaw`,
-- `polyVerify`, the certificate bound and the final assembly) follows
-- `CSLibExt/Complexity/NPComplete/ConjunctiveBooleanQueryMemNP.lean`, and `pairEqRaw`, `verify`,
-- `decodeNat_eq_of_decode`, `checkRaw_eq`, `verify_of_decode`, `verify_of_decode_none_left`,
-- `verify_of_decode_none_right`, `polyCheckRaw`, `polyVerify` and `size_decodeNat_le` are adapted
-- from its private declarations of the same names. A comment at each declaration copied or
-- adapted from another module names its source.

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CapacityAssignment

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (scan polyScan polyPair polyAppend polyDelimit
  unframeBits unframeBits_encode polyBlocks)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### The check on decoded instances -/

/-- The certificate: a list of pairs `(g, d)`, one for each link, and two numbers `s₁` and `s₂`. -/
private abbrev Certificate := List (ℕ × ℕ) × ℕ × ℕ

/-- A row with one entry per capacity of `M`, each with positive cost and positive delay
penalty. -/
private def rowOk (M : List ℕ) (row : List (ℕ × ℕ)) : Bool :=
  decide (row.length = M.length) &&
    (row.zip M).all fun p => decide (0 < p.1.1) && decide (0 < p.1.2)

/-- Two entries `(g, d)` beside their capacities `x`, `a = ((g_a, d_a), x_a)` and
`b = ((g_b, d_b), x_b)`: if `x_a < x_b`, then `g_a ≤ g_b` and `d_b ≤ d_a`. -/
private def monoPair (a b : (ℕ × ℕ) × ℕ) : Bool :=
  !decide (a.2 < b.2) || (!decide (b.1.1 < a.1.1) && !decide (a.1.2 < b.1.2))

/-- A row with one entry per capacity of `M` whose every two entries, beside their capacities,
satisfy `monoPair`. -/
private def rowMono (M : List ℕ) (row : List (ℕ × ℕ)) : Bool :=
  decide (row.length = M.length) && (row.zip M).all fun a =>
    decide (row.length = M.length) && (row.zip M).all fun b => monoPair a b

/-- The check of a certificate `(T, s₁, s₂)` against a decoded instance `(M, rows, K, J)`. -/
private def check (i : CapacityAssignmentInstance) (T : Certificate) : Bool :=
  decide i.1.Nodup && i.1.all (fun x => decide (0 < x)) && i.2.1.all (rowOk i.1) &&
    i.2.1.all (rowMono i.1) && decide (0 < i.2.2.1) && decide (0 < i.2.2.2) &&
    (decide (i.2.1.length = T.1.length) && (i.2.1.zip T.1).all fun p => p.1.contains p.2) &&
    decide ((T.1.map Prod.fst).sum + T.2.1 = i.2.2.1) &&
    decide ((T.1.map Prod.snd).sum + T.2.2 = i.2.2.2)

-- Generic glue about zipped lists, private to this proof so that maintainers can fold it, with the
-- glue that sibling membership proofs carry, into shared lemmas later. The pair of entries at one
-- position of two lists is a pair of their zip.
private theorem getElem_mem_zip {α β : Type} {l₁ : List α} {l₂ : List β} {k : ℕ}
    (h₁ : k < l₁.length) (h₂ : k < l₂.length) : (l₁[k], l₂[k]) ∈ l₁.zip l₂ := by
  rw [List.mem_iff_getElem]
  exact ⟨k, by simp [List.length_zip, h₁, h₂], by simp [List.getElem_zip]⟩

-- Generic glue, as above: a pair of the zip of two lists is the pair of their entries at some
-- position.
private theorem exists_of_mem_zip {α β : Type} {l₁ : List α} {l₂ : List β} {p : α × β}
    (h : p ∈ l₁.zip l₂) : ∃ (k : ℕ) (h₁ : k < l₁.length) (h₂ : k < l₂.length),
      p = (l₁[k], l₂[k]) := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp h
  simp only [List.length_zip, Nat.lt_min] at hk
  exact ⟨k, hk.1, hk.2, by simp [List.getElem_zip]⟩

-- The entry of a link at a capacity position, inside the bounds of the instance.
private theorem entry_eq {i : CapacityAssignmentInstance} {c k : ℕ} (hc : c < i.2.1.length)
    (hk : k < i.2.1[c].length) : entry i c k = i.2.1[c][k] := by
  rw [entry, List.getD_eq_getElem _ _ hc, List.getD_eq_getElem _ _ hk]

-- Follows the private `check_sound` of
-- `CSLibExt/Complexity/NPComplete/ConjunctiveBooleanQueryMemNP.lean`.
/-- **Soundness.** A passing certificate gives a well-formed, feasible instance. -/
private theorem check_sound {i : CapacityAssignmentInstance} {T : Certificate}
    (h : check i T = true) : WellFormed i ∧ CapacityAssignmentFeasible i := by
  obtain ⟨M, rows, K, J⟩ := i
  obtain ⟨ch, s₁, s₂⟩ := T
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hnd, hpos⟩, hrows⟩, hmono⟩, hK⟩, hJ⟩, hlen, hin⟩, hs₁⟩, hs₂⟩ := h
  simp only [rowOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hrows
  simp only [rowMono, monoPair, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at hmono
  -- Each link's pair is an entry of its row.
  have hmem : ∀ c : Fin rows.length, ch[c.1]'(hlen ▸ c.2) ∈ rows[c.1] := fun c =>
    List.contains_iff_mem.mp (hin _ (getElem_mem_zip c.2 (hlen ▸ c.2)))
  have hrl : ∀ c : Fin rows.length, rows[c.1].length = M.length := fun c =>
    (hrows _ (List.getElem_mem c.2)).1
  have hσ : ∀ c : Fin rows.length, rows[c.1].idxOf (ch[c.1]'(hlen ▸ c.2)) < M.length := fun c =>
    hrl c ▸ List.idxOf_lt_length_iff.mpr (hmem c)
  have hent : ∀ c : Fin rows.length,
      entry (M, rows, K, J) c (rows[c.1].idxOf (ch[c.1]'(hlen ▸ c.2))) = ch[c.1]'(hlen ▸ c.2) :=
    fun c => by
      rw [entry_eq c.2 (List.idxOf_lt_length_iff.mpr (hmem c))]
      exact List.getElem_idxOf _
  refine ⟨⟨hnd, hpos, fun row hr => ⟨(hrows row hr).1, fun e he => ?_⟩, ?_, hK, hJ⟩,
    fun c => ⟨_, hσ c⟩, ?_, ?_⟩
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he
    exact (hrows row hr).2 _ (getElem_mem_zip hk ((hrows row hr).1 ▸ hk))
  · intro c hc a ha b hb hab
    have hl : rows[c].length = M.length := (hrows _ (List.getElem_mem hc)).1
    rw [entry_eq hc (hl ▸ ha), entry_eq hc (hl ▸ hb)]
    rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb] at hab
    have hm := (hmono _ (List.getElem_mem hc)).2 _ (getElem_mem_zip (hl ▸ ha) ha)
    rcases hm.2 _ (getElem_mem_zip (hl ▸ hb) hb) with h | h
    · exact absurd hab (not_lt.mpr h)
    · exact ⟨h.1, h.2⟩
  · simp only [hent]
    rw [Fintype.sum_equiv (finCongr hlen) (fun c => (ch[c.1]'(hlen ▸ c.2)).1)
      (fun c => (ch[c.1]).1) fun _ => rfl, Fin.sum_univ_fun_getElem ch Prod.fst]
    omega
  · simp only [hent]
    rw [Fintype.sum_equiv (finCongr hlen) (fun c => (ch[c.1]'(hlen ▸ c.2)).2)
      (fun c => (ch[c.1]).2) fun _ => rfl, Fin.sum_univ_fun_getElem ch Prod.snd]
    omega

/-- The pairs of an assignment `σ`: for each link `c`, the pair `entry i c (σ c)` at the position
that `σ` chooses. -/
private def chosenOf (i : CapacityAssignmentInstance) (σ : Fin i.2.1.length → Fin i.1.length) :
    List (ℕ × ℕ) :=
  List.ofFn fun c => entry i c (σ c)

/-- The certificate of an assignment `σ`: its pairs, then `K` minus the sum of their costs and `J`
minus the sum of their delay penalties, each truncated at `0`. -/
private def certificateOf (i : CapacityAssignmentInstance)
    (σ : Fin i.2.1.length → Fin i.1.length) : Certificate :=
  (chosenOf i σ, i.2.2.1 - ((chosenOf i σ).map Prod.fst).sum,
    i.2.2.2 - ((chosenOf i σ).map Prod.snd).sum)

-- The total cost and the total delay penalty of an assignment are the sums of its pairs.
private theorem sum_chosenOf (i : CapacityAssignmentInstance)
    (σ : Fin i.2.1.length → Fin i.1.length) (f : ℕ × ℕ → ℕ) :
    ((chosenOf i σ).map f).sum = ∑ c : Fin i.2.1.length, f (entry i c (σ c)) := by
  rw [chosenOf, List.map_ofFn, List.sum_ofFn]
  rfl

-- Follows the private `check_complete` of
-- `CSLibExt/Complexity/NPComplete/ConjunctiveBooleanQueryMemNP.lean`.
/-- **Completeness.** A well-formed instance with an assignment `σ` whose total cost is at most
`K` and whose total delay penalty is at most `J` passes the certificate of `σ`. -/
private theorem check_complete {i : CapacityAssignmentInstance} (hw : WellFormed i)
    (σ : Fin i.2.1.length → Fin i.1.length)
    (h₁ : ∑ c : Fin i.2.1.length, (entry i c (σ c)).1 ≤ i.2.2.1)
    (h₂ : ∑ c : Fin i.2.1.length, (entry i c (σ c)).2 ≤ i.2.2.2) :
    check i (certificateOf i σ) = true := by
  obtain ⟨hnd, hpos, hrows, hmono, hK, hJ⟩ := hw
  have hs₁ := sum_chosenOf i σ Prod.fst
  have hs₂ := sum_chosenOf i σ Prod.snd
  simp only [check, certificateOf, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨hnd, hpos⟩, fun row hr => ?_⟩, fun row hr => ?_⟩, hK⟩, hJ⟩, ?_, fun p hp => ?_⟩,
    ?_⟩, ?_⟩
  · simp only [rowOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨(hrows row hr).1, fun p hp => ?_⟩
    exact (hrows row hr).2 _ (List.of_mem_zip hp).1
  · obtain ⟨c, hc, rfl⟩ := List.mem_iff_getElem.mp hr
    have hl := (hrows _ (List.getElem_mem hc)).1
    simp only [rowMono, monoPair, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
    refine ⟨hl, fun a ha => ⟨hl, fun b hb => ?_⟩⟩
    obtain ⟨k, hk₁, hk₂, rfl⟩ := exists_of_mem_zip ha
    obtain ⟨l, hl₁, hl₂, rfl⟩ := exists_of_mem_zip hb
    by_cases hlt : i.1[k] < i.1[l]
    · have hm := hmono c hc k hk₂ l hl₂ (by
        rwa [List.getD_eq_getElem _ _ hk₂, List.getD_eq_getElem _ _ hl₂])
      rw [entry_eq hc hk₁, entry_eq hc hl₁] at hm
      exact Or.inr hm
    · exact Or.inl (not_lt.mp hlt)
  · simp [chosenOf]
  · obtain ⟨c, hc₁, hc₂, rfl⟩ := exists_of_mem_zip hp
    have hl := (hrows _ (List.getElem_mem hc₁)).1
    have hk : (σ ⟨c, hc₁⟩).1 < i.2.1[c].length := by
      rw [hl]
      exact (σ ⟨c, hc₁⟩).2
    refine List.contains_iff_mem.mpr ?_
    simp only [chosenOf, List.getElem_ofFn, entry_eq hc₁ hk]
    exact List.getElem_mem hk
  · exact decide_eq_true (by rw [hs₁]; exact Nat.add_sub_cancel' h₁)
  · exact decide_eq_true (by rw [hs₂]; exact Nat.add_sub_cancel' h₂)

/-! ### The check on raw bit strings -/

-- The scan that makes a binary payload canonical: it copies each bit and remembers the last one,
-- and appends `true` when that bit is `false`. Generic glue, copied from the private `natStep`,
-- `natFinish`, `scan_nat_aux` and `scan_nat` of
-- `CSLibExt/Complexity/NPComplete/KAnonymityMemNP.lean`: sibling membership proofs carry the same
-- glue, and it is kept private so that maintainers can fold the copies into one shared lemma
-- later.
private def natStep (_ : Option Bool) (b : Bool) : Option Bool × List Bool := (some b, [b])

private def natFinish (q : Option Bool) : List Bool := if q = some false then [true] else []

private theorem scan_nat_aux (p : List Bool) (q : Option Bool) :
    scan natStep natFinish q p = p ++ natFinish (p.getLast?.or q) := by
  induction p generalizing q with
  | nil => rfl
  | cons b p ih =>
    simp only [scan, natStep, ih, List.cons_append]
    cases p <;> simp [List.getLast?_cons]

private theorem scan_nat (p : List Bool) :
    scan natStep natFinish none p = Cslib.Complexity.FramedCNF.normalizeNat p := by
  rw [scan_nat_aux, Cslib.Complexity.FramedCNF.normalizeNat]
  cases h : p.getLast? with
  | none => simp [natFinish]
  | some b => cases b <;> simp [natFinish]

-- `normFrames` and `nodupRaw` adapt the private `canonRows` of
-- `CSLibExt/Complexity/NPComplete/KAnonymityMemNP.lean`, and its test with `countCheck`, to one
-- level of frames.

/-- The frames of a raw bit string with each payload made canonical. -/
private def normFrames : List Bool → List Bool :=
  Cslib.Complexity.PolynomialEncoding.FrameMap.frameMap natStep natFinish none

-- The counter of the multiplicity check: each frame may occur at most once.
private def two : List Bool := [true, true]

/-- A raw list of natural numbers has no repeated value. -/
private def nodupRaw (s : List Bool) : Bool :=
  Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck false (normFrames s) two

-- The steps of the scans `firstFrame` and `afterFrame` of
-- `CSLibExt/Computability/Complexity/PolynomialEncoding/FrameLoop.lean`, written out so that they
-- can be mapped over frames; the proofs of `scan_fst` and `scan_snd` are those of its private
-- `firstFrame_eq` and `afterFrame_eq`. Generic glue, kept private so that maintainers can fold it
-- into a shared lemma later, like the glue that sibling membership proofs carry.
private def fstStep : Option Bool → Bool → Option Bool × List Bool
  | none, _ => (none, [])
  | some false, b => (if b then some true else none, [])
  | some true, b => (some false, [b])

private def sndStep : Option Bool → Bool → Option Bool × List Bool
  | none, b => (none, [b])
  | some false, b => (if b then some true else none, [])
  | some true, _ => (some false, [])

private theorem scan_fst : scan fstStep (fun _ => []) (some false) = firstFrame := by
  unfold firstFrame
  congr 1
  funext q b
  cases q with
  | none => rfl
  | some c => cases c <;> rfl

private theorem scan_snd : scan sndStep (fun _ => []) (some false) = afterFrame := by
  unfold afterFrame
  congr 1
  funext q b
  cases q with
  | none => rfl
  | some c => cases c <;> rfl

/-- The frames of the first fields of the payloads of a raw list of pairs. -/
private def fstFields : List Bool → List Bool :=
  Cslib.Complexity.PolynomialEncoding.FrameMap.frameMap fstStep (fun _ => []) (some false)

/-- The frames of the second fields of the payloads of a raw list of pairs. -/
private def sndFields : List Bool → List Bool :=
  Cslib.Complexity.PolynomialEncoding.FrameMap.frameMap sndStep (fun _ => []) (some false)

-- `sumInst`, `sumRaw` and `sumRaw_eq` adapt the private `guardSS`, `guard` and `guard_iff` of
-- `CSLibExt/Complexity/NPComplete/KAnonymityMemNP.lean` from a unary count to a list of binary
-- numbers.

/-- The raw SUBSET-SUM instance with target `t` whose numbers are those of the frames of `as`,
then `s`, every payload made canonical. -/
private def sumInst (t as s : List Bool) : List Bool :=
  delimit (Cslib.Complexity.FramedCNF.normalizeNat t) ++ normFrames as ++
    delimit (Cslib.Complexity.FramedCNF.normalizeNat s)

/-- The SUBSET-SUM verifier on `sumInst t as s` with the first `|u| + 1` positions selected: when
`as` lists at most `|u|` frames, it accepts exactly when their numbers and `s` add up to `t`
(`sumRaw_eq`). -/
private def sumRaw (t as s u : List Bool) : Bool :=
  Cslib.Complexity.Karp.SSVerify.ssCheck (sumInst t as s) (u.map (fun _ => true) ++ [true])

/-- A raw number `x` that is positive, that is, whose payload is not empty; read on
`delimit c ++ x`. -/
private def posRaw (_c x : List Bool) : Bool := !x.isEmpty

/-- An entry `e = (g, d)` with `g` and `d` positive (nonempty payloads), read on
`delimit c ++ delimit e ++ x`. -/
private def entryPosRaw (_c e _x : List Bool) : Bool :=
  !(firstFrame e).isEmpty && !(afterFrame e).isEmpty

/-- A row `row` with one entry per capacity of `M`, each with positive cost and delay penalty,
read on `delimit M ++ row`. -/
private def rowOkRaw (M row : List Bool) : Bool := all2 entryPosRaw [] row M

/-- Two entries beside their capacities, `((g_a, d_a), x_a)` and `((g_b, d_b), x_b)`, read on
`delimit (delimit (delimit g_a ++ d_a) ++ x_a) ++ delimit (delimit g_b ++ d_b) ++ x_b`: if
`x_a < x_b`, then `g_a ≤ g_b` and `d_b ≤ d_a`. -/
private def monoPairRaw (a eb xb : List Bool) : Bool :=
  !decide (decodeNat (afterFrame a) < decodeNat xb) ||
    (!decide (decodeNat (firstFrame eb) < decodeNat (firstFrame (firstFrame a))) &&
      !decide (decodeNat (afterFrame (firstFrame a)) < decodeNat (afterFrame eb)))

/-- The test `monoPairRaw` of an entry `e_a` beside its capacity `x_a` against every entry of
`row` beside its capacity in `M`, read on `delimit (delimit row ++ M) ++ delimit e_a ++ x_a`. -/
private def monoRowRaw (c ea xa : List Bool) : Bool :=
  all2 monoPairRaw (delimit ea ++ xa) (firstFrame c) (afterFrame c)

/-- A row whose every two entries, beside their capacities in `M`, pass `monoPairRaw`, read on
`delimit M ++ row`. -/
private def rowMonoRaw (M row : List Bool) : Bool := all2 monoRowRaw (delimit row ++ M) row M

-- Adapted from the private `pairEqRaw` of
-- `CSLibExt/Complexity/NPComplete/ConjunctiveBooleanQueryMemNP.lean`.
/-- A pair `p` equal to the pair `t`, read on `delimit t ++ p`. -/
private def pairEqRaw (t p : List Bool) : Bool :=
  decide (decodeNat (firstFrame p) = decodeNat (firstFrame t)) &&
    decide (decodeNat (afterFrame p) = decodeNat (afterFrame t))

/-- A pair `t` that is an entry of `row`, read on `delimit c ++ delimit row ++ t`. -/
private def inRowRaw (_c row t : List Bool) : Bool := anyF pairEqRaw t row

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  nodupRaw (firstFrame x) && allF posRaw [] (firstFrame x) &&
    allF rowOkRaw (firstFrame x) (firstFrame (afterFrame x)) &&
    allF rowMonoRaw (firstFrame x) (firstFrame (afterFrame x)) &&
    !(firstFrame (afterFrame (afterFrame x))).isEmpty &&
    !(afterFrame (afterFrame (afterFrame x))).isEmpty &&
    all2 inRowRaw [] (firstFrame (afterFrame x)) (firstFrame w) &&
    sumRaw (firstFrame (afterFrame (afterFrame x))) (fstFields (firstFrame w))
      (firstFrame (afterFrame w)) (firstFrame w) &&
    sumRaw (afterFrame (afterFrame (afterFrame x))) (sndFields (firstFrame w))
      (afterFrame (afterFrame w)) (firstFrame w)

-- Adapted from the private `verify` of
-- `CSLibExt/Complexity/NPComplete/ConjunctiveBooleanQueryMemNP.lean`.
/-- **The verifier.** The instance and the certificate decode, and the check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := CapacityAssignmentInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

/-! ### The raw check reads the decoded instance -/

-- Copy of the private `decodeNat_eq_of_decode` of
-- `CSLibExt/Complexity/NPComplete/ConjunctiveBooleanQueryMemNP.lean`.
private theorem decodeNat_eq_of_decode {p : List Bool} {n : ℕ}
    (h : bitDecode (α := ℕ) p = some n) : decodeNat p = n :=
  Option.some.inj h

-- Generic glue, kept private like the glue that sibling membership proofs carry, so that
-- maintainers can fold it into a shared lemma later: a payload that decodes to a number is empty
-- exactly when the number is `0`.
private theorem not_isEmpty_eq {p : List Bool} {n : ℕ} (h : bitDecode (α := ℕ) p = some n) :
    (!p.isEmpty) = decide (0 < n) := by
  rw [← decodeNat_eq_of_decode h]
  cases p with
  | nil => rfl
  | cons b p => simp [Nat.pos_iff_ne_zero, decodeNat_eq_zero_iff]

-- Generic glue, adapted from the private `canon_iff` of
-- `CSLibExt/Complexity/NPComplete/KAnonymityMemNP.lean`, which proves the same fact on its way:
-- sibling membership proofs carry the same glue, and it is kept private so that maintainers can
-- fold the copies into one shared lemma later. The multiplicity check with a counter of length two
-- accepts a sequence of frames exactly when no payload repeats.
private theorem countCheck_two (L : List (List Bool)) :
    Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck false (L.map delimit).flatten two =
      decide L.Nodup := by
  rw [Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck, undelimitBlocks_flatten_delimit]
  rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_iff, List.nodup_iff_count_le_one]
  constructor
  · intro h a
    by_cases ha : a ∈ L
    · have := h a ha
      simp [two] at this
      omega
    · rw [List.count_eq_zero_of_not_mem ha]
      omega
  · intro h a _
    have := h a
    simp [two]
    omega

-- Adapted from the private `canon_iff` of `CSLibExt/Complexity/NPComplete/KAnonymityMemNP.lean`,
-- to one level of frames.
private theorem nodupRaw_eq {s : List Bool} {sl : List ℕ}
    (h : bitDecode (α := List ℕ) s = some sl) : nodupRaw s = decide sl.Nodup := by
  rw [Cslib.Complexity.PolynomialEncoding.decode_list_nat] at h
  obtain ⟨ps, hps, rfl⟩ := Option.map_eq_some_iff.mp h
  have hs := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hps
  have hn : normFrames s = (((ps.map decodeNat).map encodeNat).map delimit).flatten := by
    rw [normFrames, hs, Cslib.Complexity.PolynomialEncoding.FrameMap.frameMap_frames]
    simp only [List.map_map, Function.comp_def, scan_nat,
      Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  have hinj : Function.Injective encodeNat := Function.LeftInverse.injective decode_encodeNat
  rw [nodupRaw, hn, countCheck_two]
  simp only [List.nodup_map_iff hinj]

-- Generic glue, kept private like the glue that sibling membership proofs carry, so that
-- maintainers can fold it into a shared lemma later: making the payloads canonical after mapping a
-- scan over frames.
private theorem normFrames_frameMap {Q : Type} (st : Q → Bool → Q × List Bool)
    (fin : Q → List Bool) (q₀ : Q) (ps : List (List Bool)) :
    normFrames (Cslib.Complexity.PolynomialEncoding.FrameMap.frameMap st fin q₀
        (ps.map delimit).flatten) =
      (ps.map fun p =>
        delimit (Cslib.Complexity.FramedCNF.normalizeNat (scan st fin q₀ p))).flatten := by
  rw [Cslib.Complexity.PolynomialEncoding.FrameMap.frameMap_frames,
    show (ps.map fun p => delimit (scan st fin q₀ p)) = (ps.map (scan st fin q₀)).map delimit by
      rw [List.map_map]; rfl,
    normFrames, Cslib.Complexity.PolynomialEncoding.FrameMap.frameMap_frames, List.map_map]
  simp only [Function.comp_def, scan_nat]

-- The canonical frames of the costs and of the delay penalties of a decoded list of pairs.
private theorem normFrames_fields {r : List Bool} {T : List (ℕ × ℕ)}
    (h : bitDecode (α := List (ℕ × ℕ)) r = some T) :
    normFrames (fstFields r) = (((T.map Prod.fst).map encodeNat).map delimit).flatten ∧
      normFrames (sndFields r) = (((T.map Prod.snd).map encodeNat).map delimit).flatten := by
  change (undelimitBlocks r).bind (List.mapM bitDecode) = some T at h
  obtain ⟨ps, hps, hm⟩ := Option.bind_eq_some_iff.mp h
  rw [Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hps, fstFields, sndFields,
    normFrames_frameMap, normFrames_frameMap, scan_fst, scan_snd]
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  clear h hps hm
  induction hf with
  | nil => exact ⟨rfl, rfl⟩
  | @cons p t ps T hp _ ih =>
    obtain ⟨g, d⟩ := t
    obtain ⟨hg, hd⟩ := decode_pair_fields hp
    simp only [List.map_cons, List.flatten_cons,
      Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, decodeNat_eq_of_decode hg,
      decodeNat_eq_of_decode hd] at ih ⊢
    rw [ih.1, ih.2]
    exact ⟨rfl, rfl⟩

-- Adapted from the private `guard_iff` of `CSLibExt/Complexity/NPComplete/KAnonymityMemNP.lean`.
private theorem sumRaw_eq {t as s u : List Bool} {l : List ℕ}
    (has : normFrames as = ((l.map encodeNat).map delimit).flatten) (hl : l.length ≤ u.length) :
    sumRaw t as s u = decide (l.sum + decodeNat s = decodeNat t) := by
  have he : sumInst t as s = Cslib.Complexity.Karp.encodeSS (l ++ [decodeNat s]) (decodeNat t) := by
    simp only [sumInst, has, Cslib.Complexity.Karp.encodeSS,
      Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, List.append_assoc, List.map_map,
      Function.comp_def, List.flatMap_def, List.map_append, List.flatten_append, List.map_cons,
      List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
  have hm : u.map (fun _ => true) ++ [true] = List.replicate (u.length + 1) true := by
    simp [List.replicate_succ']
  rw [sumRaw, he, hm, Bool.eq_iff_iff, decide_eq_true_iff,
    Cslib.Complexity.Karp.SSVerify.ssCheck_encode,
    Cslib.Complexity.SSVerifierSum.pick_all _ _ (by simp; omega)]
  simp

private theorem rowOkRaw_eq {Mr rr : List Bool} {M : List ℕ} {row : List (ℕ × ℕ)}
    (hM : bitDecode Mr = some M) (hr : bitDecode rr = some row) :
    rowOkRaw Mr rr = rowOk M row := by
  rw [rowOkRaw, rowOk, all2_decode (Q := fun (e : ℕ × ℕ) (_ : ℕ) =>
    decide (0 < e.1) && decide (0 < e.2)) hr hM]
  intro e x a b he _
  obtain ⟨g, d⟩ := a
  obtain ⟨hg, hd⟩ := decode_pair_fields he
  rw [entryPosRaw, not_isEmpty_eq hg, not_isEmpty_eq hd]

private theorem monoRowRaw_eq {Mr rr er xr : List Bool} {M : List ℕ} {row : List (ℕ × ℕ)}
    {e : ℕ × ℕ} {x : ℕ} (hM : bitDecode Mr = some M) (hr : bitDecode rr = some row)
    (he : bitDecode er = some e) (hx : bitDecode (α := ℕ) xr = some x) :
    monoRowRaw (delimit rr ++ Mr) er xr =
      (decide (row.length = M.length) && (row.zip M).all fun b => monoPair (e, x) b) := by
  rw [monoRowRaw, firstFrame_delimit, afterFrame_delimit,
    all2_decode (Q := fun (e' : ℕ × ℕ) (x' : ℕ) => monoPair (e, x) (e', x')) hr hM]
  intro eb xb a b hea hxb
  obtain ⟨g, d⟩ := e
  obtain ⟨g', d'⟩ := a
  obtain ⟨hg, hd⟩ := decode_pair_fields he
  obtain ⟨hg', hd'⟩ := decode_pair_fields hea
  simp only [monoPairRaw, monoPair, firstFrame_delimit, afterFrame_delimit,
    decodeNat_eq_of_decode hx, decodeNat_eq_of_decode hxb, decodeNat_eq_of_decode hg,
    decodeNat_eq_of_decode hd, decodeNat_eq_of_decode hg', decodeNat_eq_of_decode hd']

private theorem rowMonoRaw_eq {Mr rr : List Bool} {M : List ℕ} {row : List (ℕ × ℕ)}
    (hM : bitDecode Mr = some M) (hr : bitDecode rr = some row) :
    rowMonoRaw Mr rr = rowMono M row := by
  rw [rowMonoRaw, rowMono, all2_decode (Q := fun (e : ℕ × ℕ) (x : ℕ) =>
    decide (row.length = M.length) && (row.zip M).all fun b => monoPair (e, x) b) hr hM]
  intro er xr e x he hx
  exact monoRowRaw_eq hM hr he hx

private theorem inRowRaw_eq {c rr tr : List Bool} {row : List (ℕ × ℕ)} {t : ℕ × ℕ}
    (hr : bitDecode rr = some row) (ht : bitDecode tr = some t) :
    inRowRaw c rr tr = row.contains t := by
  rw [inRowRaw, anyF_decode (Q := fun e => decide (e = t)) hr, Bool.eq_iff_iff, List.any_eq_true,
    List.contains_iff_mem]
  · simp
  · intro p e hp
    obtain ⟨g, d⟩ := t
    obtain ⟨g', d'⟩ := e
    obtain ⟨hg, hd⟩ := decode_pair_fields ht
    obtain ⟨hg', hd'⟩ := decode_pair_fields hp
    simp only [pairEqRaw, decodeNat_eq_of_decode hg, decodeNat_eq_of_decode hd,
      decodeNat_eq_of_decode hg', decodeNat_eq_of_decode hd', Prod.mk.injEq, Bool.decide_and]

-- Adapted from the private `checkRaw_eq` of
-- `CSLibExt/Complexity/NPComplete/ConjunctiveBooleanQueryMemNP.lean`.
/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : CapacityAssignmentInstance} {T : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some T) : checkRaw x w = check i T := by
  obtain ⟨M, rows, K, J⟩ := i
  obtain ⟨ch, s₁, s₂⟩ := T
  obtain ⟨hM, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hR, hx₂⟩ := decode_pair_fields hx₁
  obtain ⟨hK, hJ⟩ := decode_pair_fields hx₂
  obtain ⟨hT, hw₁⟩ := decode_pair_fields hw
  obtain ⟨hs₁, hs₂⟩ := decode_pair_fields hw₁
  have hl : ch.length ≤ (firstFrame w).length :=
    Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hT
  rw [checkRaw, check, nodupRaw_eq hM,
    allF_decode hM (fun p n hp => by rw [posRaw, not_isEmpty_eq hp]),
    allF_decode hR (fun r row hr => rowOkRaw_eq hM hr),
    allF_decode hR (fun r row hr => rowMonoRaw_eq hM hr), not_isEmpty_eq hK, not_isEmpty_eq hJ,
    all2_decode hR hT (fun r t row u hr ht => inRowRaw_eq hr ht),
    sumRaw_eq (normFrames_fields hT).1 (by simpa using hl),
    sumRaw_eq (normFrames_fields hT).2 (by simpa using hl), decodeNat_eq_of_decode hK,
    decodeNat_eq_of_decode hJ, decodeNat_eq_of_decode hs₁, decodeNat_eq_of_decode hs₂]

-- Adapted from the private `verify_of_decode` of
-- `CSLibExt/Complexity/NPComplete/ConjunctiveBooleanQueryMemNP.lean`.
private theorem verify_of_decode {x w : List Bool} {i : CapacityAssignmentInstance}
    {T : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some T) :
    verify (x, w) = check i T := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

-- Adapted from the private `verify_of_decode_none_left` of
-- `CSLibExt/Complexity/NPComplete/ConjunctiveBooleanQueryMemNP.lean`.
private theorem verify_of_decode_none_left {x : List Bool}
    (hx : bitDecode (α := CapacityAssignmentInstance) x = none) (w : List Bool) :
    verify (x, w) = false := by
  simp [verify, hx]

-- Adapted from the private `verify_of_decode_none_right` of
-- `CSLibExt/Complexity/NPComplete/ConjunctiveBooleanQueryMemNP.lean`.
private theorem verify_of_decode_none_right {w : List Bool}
    (hw : bitDecode (α := Certificate) w = none) (x : List Bool) : verify (x, w) = false := by
  simp [verify, hw]

/-! ### The verifier is polynomial-time -/

-- Adapted from the private `polyCheckRaw` of
-- `CSLibExt/Complexity/NPComplete/ConjunctiveBooleanQueryMemNP.lean`.
private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hNorm : IsPolyTime normFrames :=
    Cslib.Complexity.PolynomialEncoding.FrameMap.polyFrameMap _ _ _
  have hFst : IsPolyTime fstFields :=
    Cslib.Complexity.PolynomialEncoding.FrameMap.polyFrameMap _ _ _
  have hSnd : IsPolyTime sndFields :=
    Cslib.Complexity.PolynomialEncoding.FrameMap.polyFrameMap _ _ _
  have hn := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have hNodup {Y : List Bool → List Bool} (hY : IsPolyTime Y) :
      IsPolyTime fun s => nodupRaw (Y s) :=
    (polyPair (hY.comp hNorm) (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst two)).comp
      (Cslib.Complexity.PolynomialEncoding.FrameCount.isPolyTime_countCheck false)
  -- Adapted from the private `polyGuard` of `CSLibExt/Complexity/NPComplete/KAnonymityMemNP.lean`.
  have hSum {t as s u : List Bool → List Bool} (ht : IsPolyTime t) (has : IsPolyTime as)
      (hs : IsPolyTime s) (hu : IsPolyTime u) :
      IsPolyTime fun z => sumRaw (t z) (as z) (s z) (u z) := by
    have mask (v : List Bool) :
        scan (fun (_ : Unit) (_ : Bool) => ((), [true])) (fun _ => [true]) () v =
          v.map (fun _ => true) ++ [true] := by
      induction v <;> simp_all [scan]
    have hi : IsPolyTime fun z => sumInst (t z) (as z) (s z) :=
      polyAppend (polyAppend ((ht.comp hn).comp polyDelimit) (has.comp hNorm))
        ((hs.comp hn).comp polyDelimit)
    have hm : IsPolyTime fun z => (u z).map (fun _ => true) ++ [true] := by
      simpa only [Function.comp_def, mask] using
        hu.comp (polyScan (fun (_ : Unit) (_ : Bool) => ((), [true])) (fun _ => [true]) ())
    exact (polyPair hi hm).comp Cslib.Complexity.Karp.isPolyTime_ssCheck
  have hPos : IsPolyTime fun s => posRaw (firstFrame s) (afterFrame s) :=
    polyNotB (hA.comp polyIsEmpty)
  have hEntry : IsPolyTime fun s =>
      entryPosRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    combine Bool.and (polyNotB (((hA.comp hF).comp hF).comp polyIsEmpty))
      (polyNotB (((hA.comp hF).comp hA).comp polyIsEmpty))
  have hRowOk : IsPolyTime fun s => rowOkRaw (firstFrame s) (afterFrame s) :=
    polyAll2 hEntry (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst []) hA hF
  have hEb := hA.comp hF
  have hXb := hA.comp hA
  have hMonoPair : IsPolyTime fun s =>
      monoPairRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    combine Bool.or (polyNotB (polyNatLt (hF.comp hA) hXb))
      (combine Bool.and (polyNotB (polyNatLt (hEb.comp hF) ((hF.comp hF).comp hF)))
        (polyNotB (polyNatLt ((hF.comp hF).comp hA) (hEb.comp hA))))
  have hMonoRow : IsPolyTime fun s =>
      monoRowRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    polyAll2 hMonoPair (polyPack hEb hXb) (hF.comp hF) (hF.comp hA)
  have hRowMono : IsPolyTime fun s => rowMonoRaw (firstFrame s) (afterFrame s) :=
    polyAll2 hMonoRow (polyPack hA hF) hA hF
  have hPairEq : IsPolyTime fun s => pairEqRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq (hA.comp hF) (hF.comp hF)) (polyNatEq (hA.comp hA) (hF.comp hA))
  have hInRow : IsPolyTime fun s =>
      inRowRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    polyAnyF hPairEq hXb hEb
  have hM := hX.comp hF
  have hR := (hX.comp hA).comp hF
  have hK := ((hX.comp hA).comp hA).comp hF
  have hJ := ((hX.comp hA).comp hA).comp hA
  have hT := hW.comp hF
  have hS₁ := (hW.comp hA).comp hF
  have hS₂ := (hW.comp hA).comp hA
  have hnil := MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst ([] : List Bool)
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and (hNodup hM) (polyAllF hPos hnil hM))
      (polyAllF hRowOk hM hR)) (polyAllF hRowMono hM hR)) (polyNotB (hK.comp polyIsEmpty)))
      (polyNotB (hJ.comp polyIsEmpty))) (polyAll2 hInRow hnil hR hT))
      (hSum hK (hT.comp hFst) hS₁ hT)) (hSum hJ (hT.comp hSnd) hS₂ hT)

-- Adapted from the private `polyVerify` of
-- `CSLibExt/Complexity/NPComplete/ConjunctiveBooleanQueryMemNP.lean`.
/-- **The verifier is polynomial-time.** -/
private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable CapacityAssignmentInstance :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_prod
        (polyDecodable_list (polyDecodable_list (polyDecodable_prod polyDecodable_nat
          polyDecodable_nat)))
        (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
      (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify]

/-! ### The certificate is short -/

-- Copy of the private `size_decodeNat_le` of
-- `CSLibExt/Complexity/NPComplete/ConjunctiveBooleanQueryMemNP.lean`.
private theorem size_decodeNat_le (p : List Bool) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat,
    ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p

-- Generic glue, kept private like the glue that sibling membership proofs carry, so that
-- maintainers can fold it into a shared lemma later: the two numbers of a decoded pair have at most
-- as many bits together as its raw payload.
private theorem size_pair_le {q : List Bool} {e : ℕ × ℕ} (h : bitDecode q = some e) :
    e.1.size + e.2.size ≤ q.length := by
  obtain ⟨g, d⟩ := e
  obtain ⟨p, r, rfl, hp, hr⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts h
  rw [← decodeNat_eq_of_decode hp, ← decodeNat_eq_of_decode hr]
  have h₁ := size_decodeNat_le p
  have h₂ := size_decodeNat_le r
  simp only [List.length_append, length_delimit]
  cases p with
  | nil => simp only [show decodeNat [] = 0 from rfl, Nat.size_zero]; omega
  | cons b p => simp only [List.length_cons] at h₁ ⊢; omega

-- The total size of the numbers of a row.
private def rowSize (row : List (ℕ × ℕ)) : ℕ := (row.map fun e => e.1.size + e.2.size).sum

-- Follows the private `length_certificateOf_le_of_decode` of
-- `CSLibExt/Complexity/NPComplete/ConjunctiveBooleanQueryMemNP.lean`.
/-- **The certificate is short.** On an encoding `x` of an instance, the certificate of an
assignment `σ` has at most `7 |x|` bits. -/
private theorem length_certificateOf_le {x : List Bool} {i : CapacityAssignmentInstance}
    (hx : bitDecode x = some i) (σ : Fin i.2.1.length → Fin i.1.length) :
    (bitEncode (certificateOf i σ)).length ≤ 7 * x.length := by
  obtain ⟨M, rows, K, J⟩ := i
  obtain ⟨Mp, r₁, rfl, -, hr₁⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  obtain ⟨Rp, r₂, rfl, hRp, hr₂⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr₁
  obtain ⟨Kp, Jp, rfl, hKp, hJp⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr₂
  have eK := decodeNat_eq_of_decode hKp
  have eJ := decodeNat_eq_of_decode hJp
  -- The rows: their number, and the total size of their numbers.
  have hnr : rows.length ≤ Rp.length :=
    Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hRp
  have hsum : (rows.map rowSize).sum ≤ Rp.length :=
    sum_le_of_decode rowSize (fun b row hb => sum_le_of_decode _ (fun q e hq => size_pair_le hq) hb)
      hRp
  -- The pairs of the certificate.
  have hpair : ∀ c : Fin rows.length,
      (entry (M, rows, K, J) c (σ c)).1.size + (entry (M, rows, K, J) c (σ c)).2.size ≤
        rowSize (rows[c.1]) := fun c => by
    by_cases hk : (σ c).1 < rows[c.1].length
    · rw [entry_eq c.2 hk]
      exact List.le_sum_of_mem (List.mem_map_of_mem (List.getElem_mem hk))
    · rw [entry, List.getD_eq_getElem _ _ c.2, List.getD_eq_default _ _ (Nat.le_of_not_lt hk)]
      simp
  have hT : (bitEncode (chosenOf (M, rows, K, J) σ)).length ≤ 7 * Rp.length := by
    have he : (bitEncode (chosenOf (M, rows, K, J) σ)).length =
        ∑ c : Fin rows.length, (2 * (bitEncode (entry (M, rows, K, J) c (σ c))).length + 1) := by
      change (((chosenOf _ σ).map bitEncode).map delimit).flatten.length = _
      simp only [List.length_flatten, Function.comp_def, length_delimit, chosenOf,
        List.map_ofFn, List.sum_ofFn]
    have hle : ∀ c : Fin rows.length,
        2 * (bitEncode (entry (M, rows, K, J) c (σ c))).length + 1 ≤ 4 * rowSize (rows[c.1]) + 3 :=
      fun c => by
        have := BinaryNatEncoding.bitEncode_pair_nat_length_le (entry (M, rows, K, J) c (σ c))
        have := hpair c
        omega
    have hs : ∑ c : Fin rows.length, rowSize (rows[c.1]) = (rows.map rowSize).sum :=
      Fin.sum_univ_fun_getElem rows rowSize
    calc _ = _ := he
      _ ≤ ∑ c : Fin rows.length, (4 * rowSize (rows[c.1]) + 3) := Finset.sum_le_sum fun c _ => hle c
      _ = 4 * (rows.map rowSize).sum + 3 * rows.length := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hs]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        ring
      _ ≤ 7 * Rp.length := by omega
  -- The two slacks are at most the bounds.
  have hs₁ : (K - ((chosenOf (M, rows, K, J) σ).map Prod.fst).sum).size ≤ Kp.length + 1 :=
    (Nat.size_le_size (Nat.sub_le _ _)).trans (eK ▸ size_decodeNat_le Kp)
  have hs₂ : (J - ((chosenOf (M, rows, K, J) σ).map Prod.snd).sum).size ≤ Jp.length + 1 :=
    (Nat.size_le_size (Nat.sub_le _ _)).trans (eJ ▸ size_decodeNat_le Jp)
  have he : bitEncode (certificateOf (M, rows, K, J) σ) =
      delimit (bitEncode (chosenOf (M, rows, K, J) σ)) ++
        (delimit (bitEncode (K - ((chosenOf (M, rows, K, J) σ).map Prod.fst).sum)) ++
          bitEncode (J - ((chosenOf (M, rows, K, J) σ).map Prod.snd).sum)) := rfl
  rw [he]
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  omega

/-- **CAPACITY ASSIGNMENT belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem capacityAssignment_mem_NP :
    capacityAssignmentDec ∈ Cslib.Complexity.NP := by
  -- The assembly follows the proof of `conjunctiveBooleanQuery_mem_NP` in
  -- `CSLibExt/Complexity/NPComplete/ConjunctiveBooleanQueryMemNP.lean`.
  classical
  refine ⟨Polynomial.C 7 * Polynomial.X, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := CapacityAssignmentInstance) x with
  | none =>
    simp [capacityAssignmentDec, hx, verify_of_decode_none_left hx]
  | some i =>
    simp only [capacityAssignmentDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, σ, h₁, h₂⟩
      refine ⟨bitEncode (certificateOf i σ), ?_, ?_⟩
      · simpa using length_certificateOf_le hx σ
      · rw [verify_of_decode hx (bitDecode_bitEncode _)]
        exact check_complete hw σ h₁ h₂
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify_of_decode_none_right hw] at hv
      | some T =>
        rw [verify_of_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.CapacityAssignment

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.LobbyingInMultipleReferendaDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.SSVerifierSum
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# LOBBYING IN MULTIPLE REFERENDA belongs to NP

For an instance with rows `E₀, …, E_{m-1}` (one per voter), target `Z` of length `n` and budget
`b`, a certificate lists two things:

* one voter record per voter, in order: whether the voter is lobbied, and its row after lobbying;
* issue records `(j, M)`: an index `j` and one bit per voter, in order, which says whether the
  voter's row after lobbying votes `Z[j]` on issue `j`.

The check `check i c` asks that the instance is well formed, that there is one voter record per
voter, that the new row of a lobbied voter is `Z` and the new row of any other voter is its old
row, that exactly `b` voters are lobbied, that the indices of the issue records are distinct
issues and that there are `n` issue records (so every issue has exactly one), and that the bits of
each issue record are right and more than half of them are true. Changing a lobbied voter's row to
`Z` can only add votes for the target, so a feasible instance has such a certificate.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed, feasible instance,
  and a well-formed, feasible instance passes the certificate of its lobbied voters, which has at
  most `40 (|x| + 1)²` bits on an encoding `x` (`length_certOf_le`).
* `checkRaw`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop`, finite-state scans over frames
  (`Cslib.Complexity.PolynomialEncoding.FrameMap`), the frame-multiplicity check
  `Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck` (distinct indices, and the strict
  majorities, compared in unary) and the SUBSET-SUM verifier
  `Cslib.Complexity.Karp.SSVerify.ssCheck` (the number of lobbied voters against the binary
  budget); `checkRaw_eq` relates it to `check`.
* `lobbyingInMultipleReferenda_mem_NP`: LOBBYING IN MULTIPLE REFERENDA belongs to NP.

The bit-string glue below (decoded bit lists in their frames, the scans, the unary count against a
binary number) is private. Sibling membership proofs carry the same glue; it is kept private so
that the copies can be folded into one shared lemma later.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.LobbyingInMultipleReferenda

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameMap
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

/-! ### The check on decoded instances -/

/-- The certificate: for each voter, whether it is lobbied and its row after lobbying; for each
issue record, the index of the issue and one bit per voter, true when the voter's new row votes
the target on that issue. -/
private abbrev Certificate := List (Bool × List Bool) × List (ℕ × List Bool)

/-- An issue record `(j, M)`, checked against the target `Z` and the voter records `V`: `j` is an
issue, `M` has one bit per voter record, the bit of a voter says whether its new row votes `Z[j]`
on issue `j`, and more than half of the bits are true. -/
private def issueOk (Z : List Bool) (V : List (Bool × List Bool)) (rec : ℕ × List Bool) : Bool :=
  decide (rec.1 < Z.length) &&
    (decide (V.length = rec.2.length) &&
      (V.zip rec.2).all fun p => p.2 == (p.1.2.getD rec.1 false == Z.getD rec.1 false)) &&
    decide (rec.2.length < 2 * rec.2.count true)

/-- The check of a certificate against a decoded instance. -/
private def check (i : LobbyingInMultipleReferendaInstance) (c : Certificate) : Bool :=
  i.1.all (fun row => decide (row.length = i.2.1.length)) &&
    decide (0 < i.2.2) && (decide (i.2.2 < i.1.length) || decide (i.1.length = i.2.2)) &&
    (decide (i.1.length = c.1.length) &&
      (i.1.zip c.1).all fun p => decide (p.2.2 = if p.2.1 then i.2.1 else p.1)) &&
    decide (c.1.countP (·.1) = i.2.2) &&
    decide (c.2.length = i.2.1.length) &&
    decide (c.2.map Prod.fst).Nodup &&
    c.2.all (issueOk i.2.1 c.1)

/-! #### Lists, `Fin` and counting -/

-- A list of length `m` is the list of its entries at the indices below `m`. The private
-- `ofFn_getD` of `CSLibExt.Complexity.KeyTheorems.OWFImpliesPNeNP` states it for bit lists.
private theorem ofFn_getD {α : Type} (l : List α) (d : α) {m : ℕ} (hm : l.length = m) :
    List.ofFn (fun r : Fin m => l.getD r.1 d) = l := by
  subst hm
  apply List.ext_getElem (by simp)
  intro k h₁ h₂
  simp

-- The number of entries of a list of length `m` that satisfy `p`, counted over `Fin m`.
private theorem card_filter_getD {α : Type} (l : List α) (d : α) (p : α → Bool) {m : ℕ}
    (hm : l.length = m) :
    (Finset.univ.filter fun r : Fin m => p (l.getD r.1 d) = true).card = l.countP p := by
  conv_rhs => rw [← ofFn_getD l d hm]
  rw [List.countP_ofFn]

-- The entries at a common index of two lists satisfy what every pair of their zip satisfies.
private theorem of_mem_zip {α β : Type} {l₁ : List α} {l₂ : List β} {P : α × β → Prop}
    (h : ∀ p ∈ l₁.zip l₂, P p) {k : ℕ} (hk₁ : k < l₁.length) (hk₂ : k < l₂.length) :
    P (l₁[k], l₂[k]) := by
  have hk : k < (l₁.zip l₂).length := by simp [hk₁, hk₂]
  have := h _ (List.getElem_mem hk)
  rwa [List.getElem_zip] at this

-- Two lists of equal length that agree entrywise on their zip are equal.
private theorem zip_beq_eq (l₁ l₂ : List Bool) :
    (decide (l₁.length = l₂.length) && (l₁.zip l₂).all fun p => p.1 == p.2) =
      decide (l₁ = l₂) := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ <;> simp
  | cons a l₁ ih =>
    cases l₂ with
    | nil => simp
    | cons b l₂ =>
      have := ih l₂
      simp only [List.length_cons, Nat.add_right_cancel_iff, List.zip_cons_cons, List.all_cons,
        List.cons.injEq] at this ⊢
      cases a <;> cases b <;> simp_all

-- `n` distinct naturals below `n` include every natural below `n`.
private theorem mem_of_nodup {L : List ℕ} {n : ℕ} (hnd : L.Nodup) (hlt : ∀ x ∈ L, x < n)
    (hlen : L.length = n) {j : ℕ} (hj : j < n) : j ∈ L := by
  have hsub : L.toFinset ⊆ Finset.range n := fun x hx =>
    Finset.mem_range.2 (hlt x (List.mem_toFinset.1 hx))
  have hcard : (Finset.range n).card ≤ L.toFinset.card := by
    rw [List.toFinset_card_of_nodup hnd, Finset.card_range, hlen]
  rw [← List.mem_toFinset, Finset.eq_of_subset_of_card_le hsub hcard]
  exact Finset.mem_range.2 hj

/-- **Soundness.** A passing certificate gives a well-formed, feasible instance: the lobbied
voters and their new rows. -/
private theorem check_sound {i : LobbyingInMultipleReferendaInstance} {c : Certificate}
    (h : check i c = true) : WellFormed i ∧ LobbyingInMultipleReferendaFeasible i := by
  classical
  obtain ⟨E, Z, b⟩ := i
  obtain ⟨V, R⟩ := c
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true]
    at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hrows, hb⟩, hbm⟩, hVlen, hV⟩, hcount⟩, hRlen⟩, hnd⟩, hR⟩ := h
  refine ⟨⟨hrows, hb, by dsimp only; omega⟩, ?_⟩
  -- The lobbied voters, and the new rows as votes.
  let S : Finset (Voter (E, Z, b)) :=
    Finset.univ.filter fun r => (V.getD r.1 (false, [])).1 = true
  let F : Voter (E, Z, b) → Issue (E, Z, b) → Bool := fun r j =>
    (V.getD r.1 (false, [])).2.getD j.1 false
  have hrow : ∀ r : Voter (E, Z, b), (V.getD r.1 (false, [])).2 =
      if (V.getD r.1 (false, [])).1 then Z else E.get r := by
    intro r
    have hr : r.1 < V.length := hVlen ▸ r.2
    have := of_mem_zip hV r.2 hr
    rw [List.getD_eq_getElem _ _ hr]
    simpa using this
  refine ⟨S, ?_, F, ?_, ?_⟩
  · rw [← hcount]
    exact card_filter_getD V (false, []) (·.1) hVlen.symm
  · intro r hr j
    have hs : (V.getD r.1 (false, [])).1 = false := by simpa [S] using hr
    simp only [F, hrow r, hs, Bool.false_eq_true, ite_false, vote]
  · intro j
    obtain ⟨rec, hrec, hj⟩ := List.mem_map.1 (mem_of_nodup hnd
      (fun x hx => by
        obtain ⟨rec, hrec, rfl⟩ := List.mem_map.1 hx
        have := hR rec hrec
        simp only [issueOk, Bool.and_eq_true, decide_eq_true_eq] at this
        exact this.1.1)
      (by simp [hRlen]) j.2)
    have hok := hR rec hrec
    obtain ⟨j', M⟩ := rec
    simp only at hj
    subst hj
    simp only [issueOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
    obtain ⟨⟨-, hMlen, hM⟩, hmaj⟩ := hok
    have hcard : (Finset.univ.filter fun r : Voter (E, Z, b) => F r j = target (E, Z, b) j) =
        Finset.univ.filter fun r : Voter (E, Z, b) => M.getD r.1 false = true := by
      apply Finset.filter_congr
      intro r _
      have hrV : r.1 < V.length := hVlen ▸ r.2
      have hrM : r.1 < M.length := hMlen ▸ hrV
      have hMr : M[r.1] = (V[r.1].2.getD j.1 false == Z.getD j.1 false) := by
        simpa using of_mem_zip hM hrV hrM
      rw [List.getD_eq_getElem _ _ hrM, hMr]
      simp only [F, target, List.getD_eq_getElem _ _ hrV, List.get_eq_getElem,
        List.getD_eq_getElem _ _ j.2, beq_iff_eq]
    have hc := card_filter_getD M false (fun x => x) (hMlen.symm.trans hVlen.symm)
    rw [hcard, hc]
    have hct : M.countP (fun x => x) = M.count true := by
      rw [List.count_eq_countP]
      congr 1
    rw [hct]
    dsimp only
    omega

/-! #### The certificate of a choice of lobbied voters -/

/-- The row of voter `r` after lobbying the voters of `S`: the target if `r ∈ S`, its row
otherwise. -/
private def lobbiedRow (i : LobbyingInMultipleReferendaInstance) (S : Finset (Voter i))
    (r : Voter i) : List Bool :=
  if r ∈ S then i.2.1 else i.1.get r

/-- The certificate of a choice `S` of lobbied voters. -/
private def certOf (i : LobbyingInMultipleReferendaInstance) (S : Finset (Voter i)) :
    Certificate :=
  (List.ofFn fun r => (decide (r ∈ S), lobbiedRow i S r),
    List.ofFn fun j : Issue i =>
      (j.1, List.ofFn fun r => (lobbiedRow i S r).getD j.1 false == i.2.1.getD j.1 false))

/-- **Completeness.** A well-formed instance with a feasible choice of lobbied voters passes the
certificate of that choice. -/
private theorem check_complete {i : LobbyingInMultipleReferendaInstance} (hw : WellFormed i)
    {S : Finset (Voter i)} (hS : S.card = i.2.2) {F : Voter i → Issue i → Bool}
    (hF : ∀ r, r ∉ S → ∀ j, F r j = vote i r j)
    (hmaj : ∀ j, i.1.length < 2 * (Finset.univ.filter fun r => F r j = target i j).card) :
    check i (certOf i S) = true := by
  classical
  obtain ⟨hrows, hb, hbm⟩ := hw
  simp only [check, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · simpa using hrows
  · simpa using hb
  · simp only [Bool.or_eq_true, decide_eq_true_eq]
    omega
  · simp [certOf]
  · simp only [certOf, List.all_eq_true, decide_eq_true_eq]
    intro p hp
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
    simp only [List.getElem_zip, List.getElem_ofFn]
    by_cases hkS : (⟨k, by simpa using hk⟩ : Voter i) ∈ S <;> simp [lobbiedRow, hkS]
  · rw [decide_eq_true_eq]
    simp only [certOf]
    rw [List.countP_ofFn, ← hS]
    congr 1
    ext r
    simp
  · simp [certOf]
  · rw [decide_eq_true_eq]
    simp only [certOf]
    rw [List.map_ofFn]
    exact List.nodup_ofFn.2 fun a b h => Fin.ext h
  · simp only [certOf, List.all_eq_true]
    intro rec hrec
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hrec
    simp only [issueOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.length_ofFn, true_and]
    refine ⟨⟨j.2, fun p hp => ?_⟩, ?_⟩
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
      simp [List.getElem_zip, List.getElem_ofFn]
    · refine (hmaj j).trans_le (Nat.mul_le_mul_left 2 ?_)
      rw [List.count_ofFn]
      apply Finset.card_le_card
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      by_cases hrS : r ∈ S
      · simp [lobbiedRow, hrS]
      · rw [hF r hrS j] at hr
        simp only [lobbiedRow, hrS, ite_false, beq_iff_eq]
        simpa [vote, target, List.getD_eq_getElem _ _ j.2] using hr

/-! ### The check on raw bit strings -/

-- Equal bits, frame by frame, of two raw bit lists with as many frames.
private def bitsEqRaw (a b : List Bool) : Bool :=
  all2 (fun _ p q => p.headD false == q.headD false) [] a b

-- A voter record `v = delimit [s] ++ F`, read with the target `Z` and the voter's row: the new
-- row `F` is `Z` when the voter is lobbied (`s`) and the voter's row otherwise.
private def voterOkRaw (Z row v : List Bool) : Bool :=
  bitsEqRaw (afterFrame v) (if (firstFrame v).headD false then Z else row)

-- The bit `μ` of a voter in an issue record, read with `delimit j ++ z`, the index of the issue
-- and the frame of its target bit, and the voter record `v = delimit [s] ++ F`: `μ` says whether
-- `F` votes the target on issue `j`.
private def entryOkRaw (c v μ : List Bool) : Bool :=
  μ.headD false ==
    ((frameAt (firstFrame c) (afterFrame v)).headD false == (afterFrame c).headD false)

-- Two `false` bits for each true entry of a raw bit list.
private def twiceTrue : List Bool → List Bool :=
  blocks [] (fun b => if b then [false, false] else []) (fun _ => [])

-- More than half of the entries of a raw bit list are true: twice the number of true entries is
-- positive and at least the number of entries plus one, compared in unary.
private def majorityRaw (M : List Bool) : Bool :=
  !(twiceTrue M).isEmpty &&
    FrameCount.countCheck true (twiceTrue M) (marks [true] M ++ [true])

-- An issue record `r = delimit j ++ M`, read with `delimit Z ++ V`.
private def issueOkRaw (c r : List Bool) : Bool :=
  frameLt (firstFrame r) (firstFrame c) &&
    all2 entryOkRaw (delimit (firstFrame r) ++ frameAt (firstFrame r) (firstFrame c))
      (afterFrame c) (afterFrame r) &&
    majorityRaw (afterFrame r)

-- The scan that keeps the second bit of a raw voter record `delimit [s] ++ F` when it is `true`:
-- the state is `none` before the first bit, `some false` before the second and `some true` after
-- it.
private def lobbiedStep : Option Bool → Bool → Option Bool × List Bool
  | none, _ => (some false, [])
  | some false, b => (some true, if b then [true] else [])
  | some true, _ => (some true, [])

-- One `true` bit per lobbied voter record.
private def lobbiedOnes (V : List Bool) : List Bool :=
  unframeBits (frameMap lobbiedStep (fun _ => []) none V)

-- The step of `firstFrame`, to run it inside `frameMap`.
private def firstStep : Option Bool → Bool → Option Bool × List Bool
  | none, _ => (none, [])
  | some false, b => (if b then some true else none, [])
  | some true, b => (some false, [b])

-- Normalizing a binary payload with a scan. Adapted from the private `natStep` and `natFinish` of
-- `CSLibExt.Complexity.NPComplete.KAnonymityMemNP`.
private def natStep (_ : Option Bool) (b : Bool) : Option Bool × List Bool := (some b, [b])

private def natFinish (q : Option Bool) : List Bool := if q = some false then [true] else []

-- The frames of the canonical binary codes of the indices of raw issue records.
private def idxCodes (R : List Bool) : List Bool :=
  frameMap natStep natFinish none (frameMap firstStep (fun _ => []) (some false) R)

-- The SUBSET-SUM instance `(1, …, 1; p)` with `|u|` ones. Adapted from the private `guardSS` of
-- `CSLibExt.Complexity.NPComplete.KAnonymityMemNP`.
private def countIsSS (p u : List Bool) : List Bool :=
  delimit (FramedCNF.normalizeNat p) ++ (u.map fun _ => delimit [true]).flatten

-- `|u|` is the binary number `p`, decided by the SUBSET-SUM verifier with the full mask. Adapted
-- from the private `guard` of `CSLibExt.Complexity.NPComplete.KAnonymityMemNP`.
private def countIs (p u : List Bool) : Bool :=
  Karp.SSVerify.ssCheck (countIsSS p u) (u.map fun _ => true)

/-- The check on a raw instance `x = delimit E ++ delimit Z ++ b` and a raw certificate
`w = delimit V ++ R`. -/
private def checkRaw (x w : List Bool) : Bool :=
  allF (fun Z row => all2 (fun _ _ _ => true) [] row Z) (firstFrame (afterFrame x))
      (firstFrame x) &&
    !(afterFrame (afterFrame x)).isEmpty &&
    (frameLt (afterFrame (afterFrame x)) (firstFrame x) ||
      frameCountEq (afterFrame (afterFrame x)) (firstFrame x)) &&
    all2 voterOkRaw (firstFrame (afterFrame x)) (firstFrame x) (firstFrame w) &&
    countIs (afterFrame (afterFrame x)) (lobbiedOnes (firstFrame w)) &&
    all2 (fun _ _ _ => true) [] (afterFrame w) (firstFrame (afterFrame x)) &&
    FrameCount.countCheck false (idxCodes (afterFrame w)) [true, true] &&
    allF issueOkRaw (delimit (firstFrame (afterFrame x)) ++ firstFrame w) (afterFrame w)

-- The verifier `verify`, the lemmas `verify_of_decode`, `verify_of_decode_none_left` and
-- `verify_of_decode_none_right`, `polyVerify` and the proof of
-- `lobbyingInMultipleReferenda_mem_NP` follow the private declarations of the same names and the
-- proof of `conjunctiveBooleanQuery_mem_NP` in
-- `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
/-- **The verifier.** The instance and the certificate decode, and the check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := LobbyingInMultipleReferendaInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

/-! ### The raw check reads the decoded instance -/

-- One direction of the private `bitDecode_list_iff` of
-- `CSLibExt.Complexity.NPComplete.KAnonymityMemNP`: a decoded list is the concatenation of the
-- frames of raw payloads, one per element, each decoding to its element.
private theorem list_parts {α : Type} [BitstringEncoding α] {r : List Bool} {as : List α}
    (h : bitDecode r = some as) :
    ∃ ps : List (List Bool), r = (ps.map delimit).flatten ∧
      List.Forall₂ (fun p a => bitDecode p = some a) ps as := by
  change (undelimitBlocks r).bind (List.mapM bitDecode) = some as at h
  obtain ⟨ps, hps, hm⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨ps, blocks_decode_sound hps, List.mapM_eq_some_iff_forall₂.mp hm⟩

-- Adapted from the private `unframeBits_frames` of
-- `CSLibExt.Complexity.NPComplete.KAnonymityMemNP`.
private theorem unframeBits_frames (zs : List (List Bool)) :
    unframeBits (zs.map delimit).flatten = zs.flatten := by
  induction zs with
  | nil => simp [unframeBits]
  | cons z zs ih =>
    simp only [List.map_cons, List.flatten_cons]
    unfold unframeBits at ih ⊢
    rw [blocks_frame, ih]
    simp

-- A raw string that decodes as a bit list is the canonical encoding of that list.
private theorem eq_frames_of_decode {x l : List Bool}
    (h : bitDecode (α := List Bool) x = some l) : x = (l.map fun b => delimit [b]).flatten := by
  obtain ⟨ps, rfl, hf⟩ := list_parts h
  congr 1
  clear h
  induction hf with
  | nil => rfl
  | cons hpa _ ih => simp [bool_eq_of_decode hpa, ih]

-- The bit at a binary index of a raw bit list, `false` past its end.
private theorem headD_frameAt {x l : List Bool} (h : bitDecode (α := List Bool) x = some l)
    (j : List Bool) : (frameAt j x).headD false = l.getD (decodeNat j) false := by
  by_cases hj : decodeNat j < l.length
  · rw [bool_eq_of_decode (frameAt_decode h hj), List.getD_eq_getElem _ _ hj]
    rfl
  · have hb : undelimitBlocks x = some (l.map fun b => [b]) := by
      rw [eq_frames_of_decode h,
        show (l.map fun b => delimit [b]) = (l.map fun b => [b]).map delimit by simp]
      exact undelimitBlocks_flatten_delimit _
    have h₁ : (l.map fun b => [b]).length ≤ decodeNat j := by simp; omega
    simp only [frameAt, hb, List.getD_eq_default _ _ h₁,
      List.getD_eq_default _ _ (Nat.le_of_not_lt hj)]
    rfl

-- The lockstep check with a trivial test compares the lengths of two decoded lists.
private theorem all2_true_decode {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {xs ys : List Bool} {as : List α} {bs : List β} (hx : bitDecode xs = some as)
    (hy : bitDecode ys = some bs) (c : List Bool) :
    all2 (fun _ _ _ => true) c xs ys = decide (as.length = bs.length) := by
  rw [all2_decode (Q := fun _ _ => true) hx hy fun _ _ _ _ _ _ => rfl]
  simp

private theorem bitsEqRaw_eq {a b la lb : List Bool} (ha : bitDecode a = some la)
    (hb : bitDecode b = some lb) : bitsEqRaw a b = decide (la = lb) := by
  rw [bitsEqRaw, all2_decode (Q := fun x y => x == y) ha hb fun p q x y hp hq => by
    rw [bool_eq_of_decode hp, bool_eq_of_decode hq]; rfl]
  exact zip_beq_eq la lb

private theorem voterOkRaw_eq {Zr rowr v Z row : List Bool} {rec : Bool × List Bool}
    (hZ : bitDecode Zr = some Z) (hrow : bitDecode rowr = some row)
    (hv : bitDecode v = some rec) :
    voterOkRaw Zr rowr v = decide (rec.2 = if rec.1 then Z else row) := by
  obtain ⟨s, F⟩ := rec
  obtain ⟨hs, hF⟩ := decode_pair_fields hv
  rw [voterOkRaw, bool_eq_of_decode hs]
  cases s
  · simpa using bitsEqRaw_eq hF hrow
  · simpa using bitsEqRaw_eq hF hZ

private theorem entryOkRaw_eq {jr Zr v μr Z : List Bool} {rec : Bool × List Bool} {μ : Bool}
    (hZ : bitDecode Zr = some Z) (hv : bitDecode v = some rec) (hμ : bitDecode μr = some μ) :
    entryOkRaw (delimit jr ++ frameAt jr Zr) v μr =
      (μ == (rec.2.getD (decodeNat jr) false == Z.getD (decodeNat jr) false)) := by
  obtain ⟨s, F⟩ := rec
  obtain ⟨-, hF⟩ := decode_pair_fields hv
  rw [entryOkRaw, firstFrame_delimit, afterFrame_delimit, headD_frameAt hF, headD_frameAt hZ,
    bool_eq_of_decode hμ]
  rfl

private theorem twiceTrue_frames (l : List Bool) :
    twiceTrue (l.map fun b => delimit [b]).flatten = List.replicate (2 * l.count true) false := by
  induction l with
  | nil => simp [twiceTrue]
  | cons a l ih =>
    simp only [List.map_cons, List.flatten_cons]
    unfold twiceTrue at ih ⊢
    rw [blocks_frame, ih]
    cases a
    · simp
    · have h2 : 2 * List.count true (true :: l) = 2 * List.count true l + 1 + 1 := by
        rw [List.count_cons_self]
        ring
      rw [h2]
      simp [List.replicate_succ]

private theorem marks_frames_bits (l : List Bool) :
    marks [true] (l.map fun b => delimit [b]).flatten = List.replicate l.length true := by
  have h := marks_frames (l.map fun b => [b]) [true]
  rw [List.map_map] at h
  rw [show ((fun b : Bool => delimit [b]) = delimit ∘ fun b => [b]) from rfl, h]
  simp

-- On a run of empty frames, the multiplicity check compares their number with `|u|`.
private theorem countCheck_replicate (k : ℕ) (u : List Bool) :
    FrameCount.countCheck true (List.replicate k false) u = (k == 0 || decide (u.length ≤ k)) := by
  have he : List.replicate k false = ((List.replicate k ([] : List Bool)).map delimit).flatten := by
    rw [List.map_replicate, show delimit [] = [false] from rfl, List.flatten_replicate_singleton]
  rw [he, FrameCount.countCheck, undelimitBlocks_flatten_delimit]
  dsimp only
  rw [List.all_replicate, List.count_replicate_self]
  cases k with
  | zero => rfl
  | succ k => simp

private theorem majorityRaw_eq {Mr M : List Bool} (h : bitDecode Mr = some M) :
    majorityRaw Mr = decide (M.length < 2 * M.count true) := by
  rw [majorityRaw, eq_frames_of_decode h, twiceTrue_frames, marks_frames_bits,
    countCheck_replicate, List.isEmpty_replicate, Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, Bool.or_eq_true,
    beq_iff_eq, decide_eq_true_eq, List.length_append, List.length_replicate, List.length_cons,
    List.length_nil]
  omega

-- On a decoded voter record, the scan keeps one bit, `true`, exactly when the voter is lobbied.
private theorem scan_lobbiedStep {p : List Bool} {rec : Bool × List Bool}
    (h : bitDecode p = some rec) :
    scan lobbiedStep (fun _ => []) none p = if rec.1 then [true] else [] := by
  obtain ⟨s, F⟩ := rec
  obtain ⟨q, r, rfl, hq, -⟩ := decoded_pair_parts h
  rw [bool_eq_of_decode hq]
  have hdone : ∀ y, scan lobbiedStep (fun _ => []) (some true) y = [] := by
    intro y
    induction y with
    | nil => rfl
    | cons c y ih => simpa [scan, lobbiedStep] using ih
  cases s <;> simp [delimit, scan, lobbiedStep, hdone]

private theorem length_lobbiedOnes {Vr : List Bool} {V : List (Bool × List Bool)}
    (h : bitDecode Vr = some V) : (lobbiedOnes Vr).length = V.countP (·.1) := by
  obtain ⟨ps, rfl, hf⟩ := list_parts h
  rw [lobbiedOnes, frameMap_frames,
    show (ps.map fun p => delimit (scan lobbiedStep (fun _ => []) none p)) =
      (ps.map (scan lobbiedStep (fun _ => []) none)).map delimit by simp [Function.comp_def],
    unframeBits_frames]
  clear h
  induction hf with
  | nil => rfl
  | @cons p rec ps' V' hpa _ ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, ih, List.countP_cons,
      scan_lobbiedStep hpa]
    split_ifs <;> simp [Nat.add_comm]

-- `scan firstStep (fun _ => []) (some false)` is `firstFrame`; the proof follows the private
-- `firstFrame_eq` of `CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop`.
private theorem scan_firstStep : scan firstStep (fun _ => []) (some false) = firstFrame := by
  unfold firstFrame
  congr 1
  funext q b
  cases q with
  | none => rfl
  | some c => cases c <;> rfl

-- Adapted from the private `scan_nat_aux` and `scan_nat` of
-- `CSLibExt.Complexity.NPComplete.KAnonymityMemNP`.
private theorem scan_nat_aux (p : List Bool) (q : Option Bool) :
    scan natStep natFinish q p = p ++ natFinish (p.getLast?.or q) := by
  induction p generalizing q with
  | nil => rfl
  | cons b p ih =>
    simp only [scan, natStep, ih, List.cons_append]
    cases p <;> simp [List.getLast?_cons]

private theorem scan_nat (p : List Bool) :
    scan natStep natFinish none p = FramedCNF.normalizeNat p := by
  rw [scan_nat_aux, FramedCNF.normalizeNat]
  cases h : p.getLast? with
  | none => simp [natFinish]
  | some b => cases b <;> simp [natFinish]

private theorem idxCodes_eq {Rr : List Bool} {R : List (ℕ × List Bool)}
    (h : bitDecode Rr = some R) :
    idxCodes Rr = (R.map fun rec => delimit (encodeNat rec.1)).flatten := by
  obtain ⟨qs, rfl, hf⟩ := list_parts h
  rw [idxCodes, frameMap_frames, scan_firstStep,
    show (qs.map fun q => delimit (firstFrame q)) = (qs.map firstFrame).map delimit by
      simp [Function.comp_def],
    frameMap_frames]
  congr 1
  clear h
  induction hf with
  | nil => rfl
  | @cons q rec qs' R' hpa _ ih =>
    obtain ⟨hj, -⟩ := decode_pair_fields (b := rec.2) (a := rec.1) hpa
    have ej : decodeNat (firstFrame q) = rec.1 := Option.some.inj hj
    simp only [List.map_cons]
    rw [ih, scan_nat, FramedCNF.normalizeNat_eq_encode_decode, ej]

-- Distinct frames of canonical codes: the indices are distinct.
private theorem countCheck_idx (R : List (ℕ × List Bool)) :
    FrameCount.countCheck false (R.map fun rec => delimit (encodeNat rec.1)).flatten
      [true, true] = decide (R.map Prod.fst).Nodup := by
  have hm : (R.map fun rec => delimit (encodeNat rec.1)) =
      ((R.map Prod.fst).map encodeNat).map delimit := by
    simp [List.map_map, Function.comp_def]
  have hinj : Function.Injective encodeNat := Function.LeftInverse.injective decode_encodeNat
  rw [hm, FrameCount.countCheck, undelimitBlocks_flatten_delimit]
  dsimp only
  rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_iff, List.nodup_iff_count_le_one]
  constructor
  · intro h a
    by_cases ha : a ∈ R.map Prod.fst
    · have := h (encodeNat a) (List.mem_map_of_mem ha)
      rw [List.count_map_of_injective _ _ hinj] at this
      simp only [List.length_cons, List.length_nil, beq_iff_eq, decide_eq_false_iff_not,
        not_le] at this
      omega
    · simp [List.count_eq_zero_of_not_mem ha]
  · intro h x hx
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
    rw [List.count_map_of_injective _ _ hinj]
    have := h a
    simp only [List.length_cons, List.length_nil, beq_iff_eq, decide_eq_false_iff_not, not_le]
    omega

private theorem issueOkRaw_eq {Zr Vr rr Z : List Bool} {V : List (Bool × List Bool)}
    {rec : ℕ × List Bool} (hZ : bitDecode Zr = some Z) (hV : bitDecode Vr = some V)
    (hr : bitDecode rr = some rec) : issueOkRaw (delimit Zr ++ Vr) rr = issueOk Z V rec := by
  obtain ⟨j, M⟩ := rec
  obtain ⟨hj, hM⟩ := decode_pair_fields hr
  have ej : decodeNat (firstFrame rr) = j := Option.some.inj hj
  rw [issueOkRaw, firstFrame_delimit, afterFrame_delimit, frameLt_decode hZ, ej,
    all2_decode (Q := fun v μ => μ == (v.2.getD j false == Z.getD j false)) hV hM
      (fun v μr vv μ hv hμ => by rw [entryOkRaw_eq hZ hv hμ, ej]),
    majorityRaw_eq hM]
  rfl

private theorem not_isEmpty_eq (p : List Bool) : (!p.isEmpty) = decide (0 < decodeNat p) := by
  rw [Bool.eq_iff_iff, Bool.not_eq_true', decide_eq_true_iff, Nat.pos_iff_ne_zero, ne_eq,
    decodeNat_eq_zero_iff]
  cases p <;> simp

-- Adapted from the private `guard_iff` of `CSLibExt.Complexity.NPComplete.KAnonymityMemNP`.
private theorem countIs_eq (p u : List Bool) : countIs p u = decide (u.length = decodeNat p) := by
  have he : countIsSS p u = Karp.encodeSS (List.replicate u.length 1) (decodeNat p) := by
    simp only [countIsSS, Karp.encodeSS, FramedCNF.normalizeNat_eq_encode_decode]
    congr 1
    induction u with
    | nil => rfl
    | cons b u ih =>
      simp only [List.map_cons, List.flatten_cons, List.length_cons, List.replicate_succ,
        List.flatMap_cons, ih]
      rfl
  have hm : (u.map fun _ => true) = List.replicate u.length true := by simp
  rw [Bool.eq_iff_iff, countIs, he, hm, Karp.SSVerify.ssCheck_encode,
    SSVerifierSum.pick_all _ _ (by simp), decide_eq_true_iff]
  simp

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : LobbyingInMultipleReferendaInstance}
    {c : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    checkRaw x w = check i c := by
  obtain ⟨E, Z, b⟩ := i
  obtain ⟨V, R⟩ := c
  obtain ⟨hE, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hZ, hB⟩ := decode_pair_fields hx₁
  obtain ⟨hV, hR⟩ := decode_pair_fields hw
  have eb : decodeNat (afterFrame (afterFrame x)) = b := Option.some.inj hB
  rw [checkRaw, check,
    allF_decode (Q := fun row => decide (row.length = Z.length)) hE
      (fun rowr row hrow => all2_true_decode hrow hZ []),
    not_isEmpty_eq, frameLt_decode hE, frameCountEq_decode hE, eb,
    all2_decode (Q := fun row v => decide (v.2 = if v.1 then Z else row)) hE hV
      (fun rowr vr row v hrow hv => voterOkRaw_eq hZ hrow hv),
    countIs_eq, length_lobbiedOnes hV, eb, all2_true_decode hR hZ [], idxCodes_eq hR,
    countCheck_idx, allF_decode (Q := issueOk Z V) hR (fun rr rec hr => issueOkRaw_eq hZ hV hr)]

private theorem verify_of_decode {x w : List Bool} {i : LobbyingInMultipleReferendaInstance}
    {c : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    verify (x, w) = check i c := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

private theorem verify_of_decode_none_left {x : List Bool}
    (hx : bitDecode (α := LobbyingInMultipleReferendaInstance) x = none) (w : List Bool) :
    verify (x, w) = false := by
  simp [verify, hx]

private theorem verify_of_decode_none_right {w : List Bool}
    (hw : bitDecode (α := Certificate) w = none) (x : List Bool) : verify (x, w) = false := by
  simp [verify, hw]

/-! ### The verifier is polynomial-time -/

-- Adapted from the private `polyGuard` of `CSLibExt.Complexity.NPComplete.KAnonymityMemNP`.
private theorem polyCountIs {f g : List Bool → List Bool} (hf : IsPolyTime f)
    (hg : IsPolyTime g) : IsPolyTime fun s => countIs (f s) (g s) := by
  have ones (u : List Bool) :
      scan (fun (_ : Unit) (_ : Bool) => ((), delimit [true])) (fun _ => []) () u =
        (u.map fun _ => delimit [true]).flatten := by
    induction u <;> simp_all [scan]
  have mask (u : List Bool) :
      scan (fun (_ : Unit) (_ : Bool) => ((), [true])) (fun _ => []) () u =
        u.map fun _ => true := by
    induction u <;> simp_all [scan]
  have hn := FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have hs : IsPolyTime fun s => countIsSS (f s) (g s) := by
    have h₁ := (hf.comp hn).comp polyDelimit
    have h₂ := hg.comp (polyScan (fun (_ : Unit) (_ : Bool) => ((), delimit [true]))
      (fun _ => []) ())
    simpa only [countIsSS, Function.comp_def, ones] using polyAppend h₁ h₂
  have hm : IsPolyTime fun s => (g s).map fun _ => true := by
    simpa only [Function.comp_def, mask] using
      hg.comp (polyScan (fun (_ : Unit) (_ : Bool) => ((), [true])) (fun _ => []) ())
  exact (polyPair hs hm).comp Karp.isPolyTime_ssCheck

-- The private `polyCount` of `CSLibExt.Complexity.NPComplete.KAnonymityMemNP`.
private theorem polyCount (dir : Bool) {f g : List Bool → List Bool} (hf : IsPolyTime f)
    (hg : IsPolyTime g) : IsPolyTime fun s => FrameCount.countCheck dir (f s) (g s) :=
  (polyPair hf hg).comp (FrameCount.isPolyTime_countCheck dir)

private theorem polyMajority {M : List Bool → List Bool} (hM : IsPolyTime M) :
    IsPolyTime fun s => majorityRaw (M s) := by
  have ht : IsPolyTime fun s => twiceTrue (M s) := hM.comp (polyBlocks _ _ _)
  have hk : IsPolyTime fun s => marks [true] (M s) ++ [true] :=
    polyAppend (hM.comp (polyBlocks _ _ _)) (polyConst [true])
  exact combine Bool.and (polyNotB (ht.comp polyIsEmpty)) (polyCount true ht hk)

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hnil := polyConst ([] : List Bool)
  have hRowLen : IsPolyTime fun s =>
      all2 (fun _ _ _ => true) [] (afterFrame s) (firstFrame s) :=
    polyAll2 (P := fun _ _ _ => true) (polyHead (polyConst [true])) hnil hA hF
  have hBit : IsPolyTime fun s =>
      (firstFrame (afterFrame s)).headD false == (afterFrame (afterFrame s)).headD false :=
    combine (· == ·) (polyHead (hA.comp hF)) (polyHead (hA.comp hA))
  have hVoter : IsPolyTime fun s =>
      voterOkRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    polyAll2 (P := fun _ p q => p.headD false == q.headD false) hBit hnil
      ((hA.comp hA).comp hA) (polyIte (polyHead ((hA.comp hA).comp hF)) hF (hA.comp hF))
  have hEntry : IsPolyTime fun s =>
      entryOkRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    combine (· == ·) (polyHead (hA.comp hA))
      (combine (· == ·) (polyHead (polyFrameAt (hF.comp hF) ((hA.comp hF).comp hA)))
        (polyHead (hF.comp hA)))
  have hIssue : IsPolyTime fun s => issueOkRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (polyFrameLt (hA.comp hF) (hF.comp hF))
      (polyAll2 hEntry (polyPack (hA.comp hF) (polyFrameAt (hA.comp hF) (hF.comp hF)))
        (hF.comp hA) (hA.comp hA)))
      (polyMajority (hA.comp hA))
  have hE := hX.comp hF
  have hZ := (hX.comp hA).comp hF
  have hB := (hX.comp hA).comp hA
  have hV := hW.comp hF
  have hR := hW.comp hA
  have hOnes : IsPolyTime lobbiedOnes :=
    (polyFrameMap lobbiedStep (fun _ => []) none).comp (polyBlocks [] (fun b => [b]) fun _ => [])
  have hIdx : IsPolyTime idxCodes :=
    (polyFrameMap firstStep (fun _ => []) (some false)).comp (polyFrameMap natStep natFinish none)
  have c₁ := polyAllF (P := fun Z row => all2 (fun _ _ _ => true) [] row Z) hRowLen hZ hE
  have c₂ := polyNotB (hB.comp polyIsEmpty)
  have c₃ := combine Bool.or (polyFrameLt hB hE) (polyFrameCountEq hB hE)
  have c₄ := polyAll2 hVoter hZ hE hV
  have c₅ := polyCountIs hB (hV.comp hOnes)
  have c₆ := polyAll2 (P := fun _ _ _ => true) (polyHead (polyConst [true])) hnil hR hZ
  have c₇ := polyCount false (hR.comp hIdx) (polyConst [true, true])
  have c₈ := polyAllF hIssue (polyPack hZ hV) hR
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and c₁ c₂) c₃) c₄) c₅) c₆) c₇) c₈

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable LobbyingInMultipleReferendaInstance :=
    polyDecodable_prod (polyDecodable_list (polyDecodable_list polyDecodable_bool))
      (polyDecodable_prod (polyDecodable_list polyDecodable_bool) polyDecodable_nat)
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list (polyDecodable_prod polyDecodable_bool
      (polyDecodable_list polyDecodable_bool)))
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat
        (polyDecodable_list polyDecodable_bool)))
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify]

/-! ### The certificate is short -/

-- A list whose elements have encodings of at most `k` bits has an encoding of at most
-- `|l| (2k + 1)` bits: the general form of the private `length_encode_pairs_le` of
-- `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
private theorem length_bitEncode_list_le {α : Type} [BitstringEncoding α] (l : List α) (k : ℕ)
    (h : ∀ a ∈ l, (bitEncode a).length ≤ k) : (bitEncode l).length ≤ l.length * (2 * k + 1) := by
  induction l with
  | nil => change (0 : ℕ) ≤ _; exact Nat.zero_le _
  | cons a l ih =>
    have ha := h a (by simp)
    have hl := ih fun b hb => h b (by simp [hb])
    change (delimit (bitEncode a) ++ bitEncode l).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- **The certificate is short.** On an encoding `x` of a well-formed instance, the certificate of
a choice of lobbied voters is at most `40 (|x| + 1)²` bits long. -/
private theorem length_certOf_le {x : List Bool} {i : LobbyingInMultipleReferendaInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) (S : Finset (Voter i)) :
    (bitEncode (certOf i S)).length ≤ 40 * (x.length + 1) ^ 2 := by
  obtain ⟨E, Z, b⟩ := i
  have hrows := hw.1
  obtain ⟨p, r, rfl, hp, hr⟩ := decoded_pair_parts hx
  obtain ⟨q, t, rfl, hq, -⟩ := decoded_pair_parts hr
  have hm : E.length ≤ p.length := decoded_list_length_le hp
  have hn : Z.length ≤ q.length := decoded_list_length_le hq
  have hmn : E.length * Z.length ≤ p.length := by
    have h := sum_le_of_decode (fun row : List Bool => row.length)
      (fun _ _ hb => decoded_list_length_le hb) hp
    rwa [List.map_congr_left (fun row hrow => hrows row hrow), List.map_const',
      List.sum_replicate, smul_eq_mul] at h
  have hV : (bitEncode (certOf (E, Z, b) S).1).length ≤
      E.length * (2 * (3 * Z.length + 3) + 1) := by
    have h := length_bitEncode_list_le (certOf (E, Z, b) S).1 (3 * Z.length + 3) (by
      intro v hv
      obtain ⟨r, rfl⟩ := List.mem_ofFn.1 hv
      change (delimit (bitEncode (decide (r ∈ S))) ++ bitEncode (lobbiedRow (E, Z, b) S r)).length
        ≤ _
      have hl : (lobbiedRow (E, Z, b) S r).length = Z.length := by
        unfold lobbiedRow
        split_ifs
        · rfl
        · exact hrows _ (List.get_mem _ _)
      rw [List.length_append, length_delimit, length_bitEncode_bits, hl]
      change 2 * 1 + 1 + 3 * Z.length ≤ _
      omega)
    simpa [certOf] using h
  have hR : (bitEncode (certOf (E, Z, b) S).2).length ≤
      Z.length * (2 * (2 * Z.length + 1 + 3 * E.length) + 1) := by
    have h := length_bitEncode_list_le (certOf (E, Z, b) S).2 (2 * Z.length + 1 + 3 * E.length) (by
      intro rec hrec
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hrec
      change (delimit (bitEncode j.1) ++ bitEncode (List.ofFn fun r =>
        (lobbiedRow (E, Z, b) S r).getD j.1 false == Z.getD j.1 false)).length ≤ _
      have hj : j.1.size ≤ Z.length := Nat.size_le.2 (j.2.trans Nat.lt_two_pow_self)
      rw [List.length_append, length_delimit, length_bitEncode_bits, List.length_ofFn,
        BinaryNatEncoding.length_bitEncode]
      dsimp only
      omega)
    simpa [certOf] using h
  have he : (bitEncode (certOf (E, Z, b) S)).length =
      2 * (bitEncode (certOf (E, Z, b) S).1).length + 1 +
        (bitEncode (certOf (E, Z, b) S).2).length := by
    change (delimit (bitEncode (certOf (E, Z, b) S).1) ++ bitEncode (certOf (E, Z, b) S).2).length
      = _
    rw [List.length_append, length_delimit]
  rw [he]
  simp only [List.length_append, length_delimit]
  set m := E.length
  set n := Z.length
  set L := 2 * p.length + 1 + (2 * q.length + 1 + t.length)
  have hmL : m ≤ L := by omega
  have hnL : n ≤ L := by omega
  have hmnL : m * n ≤ L := by omega
  have hnn : n * n ≤ L * L := Nat.mul_le_mul hnL hnL
  have hV' : (bitEncode (certOf (E, Z, b) S).1).length ≤ 6 * (m * n) + 7 * m := by
    nlinarith
  have hR' : (bitEncode (certOf (E, Z, b) S).2).length ≤ 4 * (n * n) + 6 * (m * n) + 3 * n := by
    nlinarith
  nlinarith

/-- **LOBBYING IN MULTIPLE REFERENDA belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem lobbyingInMultipleReferenda_mem_NP :
    lobbyingInMultipleReferendaDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 40 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := LobbyingInMultipleReferendaInstance) x with
  | none =>
    simp [lobbyingInMultipleReferendaDec, hx, verify_of_decode_none_left hx]
  | some i =>
    simp only [lobbyingInMultipleReferendaDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, S, hS, F, hF, hmaj⟩
      refine ⟨bitEncode (certOf i S), ?_, ?_⟩
      · simpa using length_certOf_le hx hw S
      · rw [verify_of_decode hx (bitDecode_bitEncode _)]
        exact check_complete hw hS hF hmaj
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify_of_decode_none_right hw] at hv
      | some c =>
        rw [verify_of_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.LobbyingInMultipleReferenda

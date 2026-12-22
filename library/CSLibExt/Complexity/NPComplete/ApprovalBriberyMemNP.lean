/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ApprovalBriberyDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameChains
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Forall2

/-!
# APPROVAL BRIBERY belongs to NP

This module proves `approvalBribery_mem_NP`. A certificate for an instance `(c, V, p, k)` lists

* the new ballots, voter by voter, each with a mark that says whether it may differ from the
  voter's old ballot;
* a number `A`, the number of approvals of `p` in the new ballots;
* for each candidate `u`, its column: the entries of the new ballots for `u`, voter by voter.

The check `check` asks that the instance is well formed, that each new ballot has `c` entries and
is marked or equal to the old ballot, that at most `k` ballots are marked, that the candidates of
the columns are `c` many and increase strictly, followed by `c` (`chainTo`), so that every
candidate has a column, and that each column agrees with the new ballots and has at most `A`
approvals, exactly `A` for `p` (`check_sound`). An instance without voters needs no certificate.
The certificate of a solution passes and is short (`check_complete`,
`length_encode_certificate_le`).

`checkRaw` reads the check on the raw input with the loops over frames of
`Cslib.Complexity.PolynomialEncoding.FrameLoop`; `chainToRaw` checks consecutive frames, the last
one followed by the frame of `(c, [])`. The numbers of marked ballots and of approvals in a column
are frame counts compared with binary numbers (`frameLt`, `frameCountEq`): the frame transformer
`Cslib.Complexity.PolynomialEncoding.FrameChains.trueMarks` writes one frame for each frame whose
last bit is `true`, which is a marked row or an approval.

The verifier `verify` and `polyVerify` are adapted from
`ConjunctiveBooleanQueryMemNP`, `list_parts` is the forward direction of `bitDecode_list_iff` of
`KAnonymityMemNP`, and `length_encode_list_le` is a copy of the lemma of the same name of
`EdgeMatchingPuzzle`; each says so where it is declared. The other helpers are derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ApprovalBribery

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (polyAppend polyDelimit unframeBits polyBlocks)
open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity.PolynomialEncoding.FrameChains

/-! ### The check on decoded instances -/

-- A new ballot, with a mark that says whether it may differ from the voter's old ballot.
private abbrev Row := List Bool × Bool

-- A candidate with its column: the entries of the new ballots for the candidate.
private abbrev Entry := ℕ × List Bool

-- The certificate: the marked new ballots, the number of approvals of `p`, and the columns.
private abbrev Certificate := List Row × ℕ × List Entry

-- The new ballot of `r` has `c` entries, and `r` is marked or its ballot is the old ballot `v`.
private def rowOk (c : ℕ) (v : List Bool) (r : Row) : Bool :=
  decide (r.1.length = c) && (r.2 || decide (v = r.1))

-- The entry `(u, f)`: `f` is the column of `u` in the new ballots of `R`, with at most `A`
-- approvals, and exactly `A` when `u` is `p`.
private def entryOk (R : List Row) (A p : ℕ) (e : Entry) : Bool :=
  (decide (R.length = e.2.length) && (R.zip e.2).all fun q => q.1.1.getD e.1 false == q.2) &&
    decide (e.2.count true ≤ A) && (!decide (e.1 = p) || decide (e.2.count true = A))

-- Consecutive entries of `L`, the last one followed by `z`, pass `Q`; `false` for the empty
-- list.
private def chainTo {α : Type} (Q : α → α → Bool) (L : List α) (z : α) : Bool :=
  decide (L.length = (L.tail ++ [z]).length) && (L.zip (L.tail ++ [z])).all fun q => Q q.1 q.2

-- The check of a certificate `(R, A, E)` against a decoded instance `(c, V, p, k)`.
private def check (i : ApprovalBriberyInstance) (T : Certificate) : Bool :=
  i.2.1.all (fun v => decide (v.length = i.1)) && decide (i.2.2.1 < i.1) &&
    (decide (i.2.1 = []) ||
      ((decide (i.2.1.length = T.1.length) && (i.2.1.zip T.1).all fun q => rowOk i.1 q.1 q.2) &&
        decide ((T.1.map Prod.snd).count true ≤ i.2.2.2) && decide (T.2.2.length = i.1) &&
        chainTo (fun e e' : Entry => decide (e.1 < e'.1)) T.2.2 (i.1, []) &&
        T.2.2.all (entryOk T.1 T.2.1 i.2.2.1)))

/-! ### Soundness of the check -/

private theorem forall₂_of_all_zip {α β : Type} {P : α → β → Bool} {l : List α} {l' : List β}
    (hl : l.length = l'.length) (h : (l.zip l').all (fun q => P q.1 q.2) = true) :
    List.Forall₂ (fun a b => P a b = true) l l' :=
  List.forall₂_iff_zip.2 ⟨hl, fun hab => List.all_eq_true.1 h _ hab⟩

-- Every new ballot of passing rows has `c` entries.
private theorem length_of_rows {V : List (List Bool)} {R : List Row} {c : ℕ}
    (h : List.Forall₂ (fun v r => rowOk c v r = true) V R) : ∀ r ∈ R, r.1.length = c := by
  induction h with
  | nil => simp
  | cons hvr _ ih =>
    intro r hr
    rcases List.mem_cons.1 hr with rfl | hr
    · simp only [rowOk, Bool.and_eq_true, decide_eq_true_eq] at hvr
      exact hvr.1
    · exact ih r hr

-- The voters whose ballot changes are at most the marked ones.
private theorem countP_ne_le {V : List (List Bool)} {R : List Row} {c : ℕ}
    (h : List.Forall₂ (fun v r => rowOk c v r = true) V R) :
    (V.zip (R.map Prod.fst)).countP (fun q => decide (q.1 ≠ q.2)) ≤
      (R.map Prod.snd).count true := by
  induction h with
  | nil => simp
  | @cons v r V R hvr _ ih =>
    simp only [rowOk, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at hvr
    rw [List.map_cons, List.map_cons, List.zip_cons_cons, List.countP_cons, List.count_cons]
    refine Nat.add_le_add ih ?_
    rcases hvr.2 with hb | heq
    · simp only [hb, beq_self_eq_true, ite_true]
      split <;> omega
    · simp [heq]

-- A column that agrees with the new ballots counts the approvals of its candidate.
private theorem approvals_eq {R : List Row} {f : List Bool} {u : ℕ}
    (h : List.Forall₂ (fun r b => (r.1.getD u false == b) = true) R f) :
    approvals (R.map Prod.fst) u = f.count true := by
  induction h with
  | nil => rfl
  | @cons r b R f hrb _ ih =>
    simp only [beq_iff_eq] at hrb
    simp only [approvals, List.map_cons, List.countP_cons, List.count_cons] at ih ⊢
    rw [ih, hrb]
    cases b <;> rfl

private theorem entry_spec {R : List Row} {A p : ℕ} {e : Entry} (h : entryOk R A p e = true) :
    approvals (R.map Prod.fst) e.1 ≤ A ∧ (e.1 = p → approvals (R.map Prod.fst) e.1 = A) := by
  simp only [entryOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨hl, hz⟩, hle⟩, hp⟩ := h
  rw [approvals_eq (forall₂_of_all_zip hl hz)]
  refine ⟨hle, fun he => ?_⟩
  rcases hp with hp | hp
  · exact absurd he hp
  · exact hp

-- `c` numbers below `c` that increase strictly are every number below `c`.
private theorem mem_of_isChain {us : List ℕ} {c : ℕ} (hc : us.IsChain (· < ·))
    (hlt : ∀ u ∈ us, u < c) (hlen : us.length = c) {x : ℕ} (hx : x < c) : x ∈ us := by
  have hnd : us.Nodup := hc.pairwise.nodup
  have hsub : us.toFinset ⊆ Finset.range c := fun u hu =>
    Finset.mem_range.2 (hlt u (List.mem_toFinset.1 hu))
  have heq : us.toFinset = Finset.range c :=
    Finset.eq_of_subset_of_card_le hsub
      (by rw [List.toFinset_card_of_nodup hnd, hlen, Finset.card_range])
  exact List.mem_toFinset.1 (heq ▸ Finset.mem_range.2 hx)

-- Entries whose candidates increase strictly, the last one followed by `z`, have a strictly
-- increasing list of candidates, all below the first component of `z`.
private theorem chainTo_lt : ∀ {E : List Entry} {z : Entry},
    chainTo (fun e e' : Entry => decide (e.1 < e'.1)) E z = true →
      (E.map Prod.fst).IsChain (· < ·) ∧ ∀ u ∈ E.map Prod.fst, u < z.1
  | [], _, h => by simp [chainTo] at h
  | [a], z, h => by
    simp only [chainTo, List.tail_cons, List.nil_append, List.length_cons,
      List.length_nil, decide_true, List.zip_cons_cons, List.zip_nil_left, List.all_cons,
      List.all_nil, Bool.and_true, Bool.true_and, decide_eq_true_eq] at h
    exact ⟨.singleton _, by simpa using h⟩
  | a :: b :: E, z, h => by
    simp only [chainTo, List.tail_cons, List.cons_append, List.length_cons, List.length_append,
      List.zip_cons_cons, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨-, hab, hrest⟩ := h
    obtain ⟨hc, hlt⟩ := chainTo_lt (E := b :: E) (z := z) (by
      simp only [chainTo, List.tail_cons, List.length_cons, List.length_append, Bool.and_eq_true,
        decide_eq_true_eq]
      exact ⟨rfl, hrest⟩)
    refine ⟨.cons_cons hab hc, fun u hu => ?_⟩
    rcases List.mem_cons.1 hu with rfl | hu
    · exact hab.trans (hlt _ List.mem_cons_self)
    · exact hlt u hu

/-- **Soundness.** A passing certificate gives a well-formed and feasible instance. -/
private theorem check_sound {i : ApprovalBriberyInstance} {T : Certificate}
    (h : check i T = true) : WellFormed i ∧ ApprovalBriberyFeasible i := by
  obtain ⟨c, V, p, k⟩ := i
  obtain ⟨R, A, E⟩ := T
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hV, hp⟩, hrest⟩ := h
  refine ⟨⟨fun v hv => by simpa using List.all_eq_true.1 hV v hv, hp⟩, ?_⟩
  rcases hrest with rfl | ⟨⟨⟨⟨⟨hlen, hrows⟩, hcnt⟩, hE⟩, hchain⟩, hent⟩
  · exact ⟨[], rfl, by simp, by simp, fun x _ => by simp [approvals]⟩
  · have hF := forall₂_of_all_zip hlen hrows
    refine ⟨R.map Prod.fst, by simp [hlen], fun w hw => ?_, (countP_ne_le hF).trans hcnt,
      fun x hx => ?_⟩
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hw
      exact length_of_rows hF r hr
    · obtain ⟨hus, hlt⟩ := chainTo_lt hchain
      have hlenE : (E.map Prod.fst).length = c := by simp [hE]
      obtain ⟨ex, hex, rfl⟩ := List.mem_map.1 (mem_of_isChain hus hlt hlenE hx)
      obtain ⟨ep, hep, hpe⟩ := List.mem_map.1 (mem_of_isChain hus hlt hlenE hp)
      have hx' := entry_spec (List.all_eq_true.1 hent ex hex)
      have hp' := entry_spec (List.all_eq_true.1 hent ep hep)
      rw [← hpe, hp'.2 hpe]
      exact hx'.1

/-! ### Completeness of the check -/

private theorem map_fst_zipWith {α : Type} (g : α → List Bool → Bool) :
    ∀ (V : List α) (W : List (List Bool)), V.length = W.length →
      (List.zipWith (fun v w => (w, g v w)) V W).map Prod.fst = W
  | [], [], _ => rfl
  | _ :: V, _ :: W, h => by
    simp only [List.zipWith_cons_cons, List.map_cons, List.cons.injEq, true_and]
    exact map_fst_zipWith g V W (by simpa using h)

private theorem count_marks_zipWith :
    ∀ (V W : List (List Bool)),
      ((List.zipWith (fun v w => (w, decide (v ≠ w))) V W).map Prod.snd).count true =
        (V.zip W).countP fun q => decide (q.1 ≠ q.2)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | v :: V, w :: W => by
    simp only [List.zipWith_cons_cons, List.map_cons, List.zip_cons_cons, List.count_cons,
      List.countP_cons, count_marks_zipWith V W]
    by_cases h : v = w <;> simp [h]

private theorem all_rows_zipWith {c : ℕ} :
    ∀ (V W : List (List Bool)), (∀ w ∈ W, w.length = c) →
      ((V.zip (List.zipWith (fun v w => (w, decide (v ≠ w))) V W)).all
        fun q => rowOk c q.1 q.2) = true
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | v :: V, w :: W, h => by
    simp only [List.zipWith_cons_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true]
    refine ⟨?_, all_rows_zipWith V W fun w' hw' => h w' (List.mem_cons_of_mem _ hw')⟩
    simp only [rowOk, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true]
    exact ⟨h w (by simp), by by_cases hvw : v = w <;> simp [hvw]⟩

-- The entries of the candidates `0, …, c - 1`, followed by `(c, [])`, increase strictly.
private theorem chainTo_ofFn {c : ℕ} (hc : 0 < c) (g : ℕ → List Bool) :
    chainTo (fun e e' : Entry => decide (e.1 < e'.1))
      (List.ofFn fun u : Fin c => ((u : ℕ), g u)) (c, []) = true := by
  unfold chainTo
  rw [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨by simp only [List.length_ofFn, List.length_append, List.length_tail,
    List.length_singleton]; omega, List.all_eq_true.2 fun q hq => ?_⟩
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hq
  simp only [List.length_zip, List.length_append, List.length_tail, List.length_ofFn,
    List.length_singleton] at hk
  rw [List.getElem_zip, decide_eq_true_eq, List.getElem_ofFn]
  by_cases h : k < c - 1
  · rw [List.getElem_append_left (by simp only [List.length_tail, List.length_ofFn]; omega),
      List.getElem_tail, List.getElem_ofFn]
    simp
  · rw [List.getElem_append_right (by simp only [List.length_tail, List.length_ofFn]; omega)]
    simp only [List.getElem_singleton]
    omega

/-- **Completeness.** A well-formed feasible instance passes a certificate whose rows are the voters
with new ballots of `c` entries, whose number of approvals is at most the number of voters, and
whose `c` entries have candidates below `c` and columns of one entry per voter. -/
private theorem check_complete {i : ApprovalBriberyInstance} (hw : WellFormed i)
    (hf : ApprovalBriberyFeasible i) :
    ∃ T : Certificate, check i T = true ∧ T.1.length = i.2.1.length ∧
      (∀ r ∈ T.1, r.1.length = i.1) ∧ T.2.1 ≤ i.2.1.length ∧ T.2.2.length = i.1 ∧
      ∀ e ∈ T.2.2, e.1 < i.1 ∧ e.2.length = i.2.1.length := by
  classical
  obtain ⟨c, V, p, k⟩ := i
  obtain ⟨hV, hp⟩ := hw
  obtain ⟨W, hWlen, hW, hcnt, hwin⟩ := hf
  let R : List Row := List.zipWith (fun v w => (w, decide (v ≠ w))) V W
  let col : ℕ → List Bool := fun u => W.map fun w => w.getD u false
  let E : List Entry := List.ofFn fun u : Fin c => ((u : ℕ), col u)
  have hRlen : R.length = V.length := by simp [R, hWlen]
  have hRW : R.map Prod.fst = W := map_fst_zipWith _ V W hWlen.symm
  refine ⟨(R, approvals W p, E), ?_, hRlen, ?_, ?_, by simp [E], ?_⟩
  · simp only [check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    refine ⟨⟨List.all_eq_true.2 fun v hv => by simpa using hV v hv, hp⟩, Or.inr ?_⟩
    refine ⟨⟨⟨⟨⟨hRlen.symm, all_rows_zipWith V W hW⟩, ?_⟩, by simp [E]⟩, chainTo_ofFn
      (lt_of_le_of_lt (Nat.zero_le _) hp) col⟩, ?_⟩
    · rw [count_marks_zipWith]
      exact hcnt
    · rw [List.all_eq_true]
      intro e he
      obtain ⟨u, rfl⟩ := List.mem_ofFn.1 he
      have hcol : col u = R.map fun r => r.1.getD u false := by
        simp only [col, ← hRW, List.map_map, Function.comp_def]
      have hc : (col u).count true = approvals W u := by
        simp only [col, List.count_eq_countP, List.countP_map, Function.comp_def, beq_true,
          approvals]
      simp only [entryOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
        decide_eq_false_iff_not]
      refine ⟨⟨⟨by simp [col, hRlen, hWlen], ?_⟩, ?_⟩, ?_⟩
      · rw [hcol, all_zip_map_self R (fun r : Row => r.1.getD (u : ℕ) false)
          (fun r b => r.1.getD (u : ℕ) false == b)]
        simp
      · rw [hc]
        exact hwin u u.isLt
      · rw [hc]
        by_cases hu : (u : ℕ) = p
        · exact Or.inr (by rw [hu])
        · exact Or.inl hu
  · intro r hr
    have : r.1 ∈ W := by
      rw [← hRW]
      exact List.mem_map_of_mem hr
    exact hW _ this
  · exact (List.countP_le_length).trans (by simp [hWlen])
  · intro e he
    obtain ⟨u, rfl⟩ := List.mem_ofFn.1 he
    simp [col, hWlen]

-- An instance without voters passes any certificate when it is well formed.
private theorem check_nil {c p k : ℕ} (hp : p < c) (T : Certificate) :
    check (c, [], p, k) T = true := by
  simp [check, hp]

/-! ### Raw lists and marks -/

-- A raw list that decodes is the concatenation of the frames of raw payloads, one for each
-- element. Copy of the forward direction of the public `bitDecode_list_iff` of
-- `CSLibExt.Complexity.NPComplete.KAnonymityMemNP` (see also FrameLoop's `blocks_of_decode`); the
-- same as the private `list_parts` of `CSLibExt.Complexity.NPComplete.EdgeMatchingPuzzle`.
private theorem list_parts {α : Type} [BitstringEncoding α] {r : List Bool} {as : List α}
    (h : bitDecode r = some as) :
    ∃ ps : List (List Bool), r = (ps.map delimit).flatten ∧
      List.Forall₂ (fun p a => bitDecode p = some a) ps as := by
  change (undelimitBlocks r).bind (List.mapM bitDecode) = some as at h
  obtain ⟨ps, hps, hm⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨ps, blocks_decode_sound hps, List.mapM_eq_some_iff_forall₂.mp hm⟩

-- The marks of raw rows: one frame for each marked row.
private theorem marks_rows {y : List Bool} {R : List Row} (h : bitDecode y = some R) :
    trueMarks y = List.replicate ((R.map Prod.snd).count true) false := by
  obtain ⟨ps, rfl, hps⟩ := list_parts h
  rw [trueMarks_flatten_delimit]
  congr 1
  clear h
  induction hps with
  | nil => rfl
  | @cons p r ps R hp _ ih =>
    obtain ⟨W, b⟩ := r
    obtain ⟨q, t, rfl, -, ht⟩ := decoded_pair_parts hp
    rw [bool_eq_of_decode ht]
    cases b <;> simp [ih, List.getLast?_append]

-- A raw list is empty exactly when its value is.
private theorem isEmpty_decode {α : Type} [BitstringEncoding α] {r : List Bool} {as : List α}
    (h : bitDecode r = some as) : r.isEmpty = decide (as = []) := by
  obtain ⟨ps, rfl, hps⟩ := list_parts h
  cases hps with
  | nil => rfl
  | @cons p a ps as _ _ =>
    have hne : (delimit p ++ (ps.map delimit).flatten).isEmpty = false := by cases p <;> rfl
    simp only [List.map_cons, List.flatten_cons, hne]
    simp

-- In a raw list of Booleans `W`, the frame at the binary index `j` holds the entry of `W` at the
-- value of `j`, and is empty past the end of `W`.
private theorem frameAt_bit {y W : List Bool} (h : bitDecode (α := List Bool) y = some W)
    (j : List Bool) : (frameAt j y).headD false = W.getD (decodeNat j) false := by
  rw [eq_flatten_of_bitDecode_bools h]
  have he : (W.map fun b => delimit [b]).flatten = ((W.map fun b => [b]).map delimit).flatten := by
    rw [List.map_map]
    rfl
  rw [he]
  simp only [frameAt, undelimitBlocks_flatten_delimit]
  by_cases hj : decodeNat j < W.length
  · rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getD_eq_getElem _ _ hj]
    simp
  · rw [List.getD_eq_default _ _ (by simpa using hj), List.getD_eq_default _ _ (by omega)]
    rfl

/-! ### Checks of consecutive frames -/

-- Consecutive frames of `xs`, the last one followed by the frame `δ(z)`, pass `P` with the
-- context `c`.
private def chainToRaw (P : List Bool → List Bool → List Bool → Bool) (c xs z : List Bool) :
    Bool :=
  all2 P c xs (afterFrame xs ++ delimit z)

private theorem chainToRaw_eq {α : Type} [BitstringEncoding α]
    {P : List Bool → List Bool → List Bool → Bool} {Q : α → α → Bool} {c xs z : List Bool}
    {L : List α} {zv : α} (hxs : bitDecode (α := List α) xs = some L)
    (hz : bitDecode (α := α) z = some zv)
    (hPQ : ∀ b b' a a', bitDecode (α := α) b = some a → bitDecode (α := α) b' = some a' →
      P c b b' = Q a a') :
    chainToRaw P c xs z = chainTo Q L zv := by
  obtain ⟨bs, rfl, hf⟩ := list_parts hxs
  have hshift : afterFrame (bs.map delimit).flatten ++ delimit z =
      ((bs.tail ++ [z]).map delimit).flatten := by
    cases bs <;> simp
  have hft : List.Forall₂ (fun b a => bitDecode (α := α) b = some a) (bs.tail ++ [z])
      (L.tail ++ [zv]) := by
    refine List.rel_append ?_ (List.Forall₂.cons hz List.Forall₂.nil)
    cases hf with
    | nil => exact List.Forall₂.nil
    | cons _ h => exact h
  have hdec : ∀ {bs : List (List Bool)} {L : List α},
      List.Forall₂ (fun b a => bitDecode (α := α) b = some a) bs L →
        bitDecode (α := List α) (bs.map delimit).flatten = some L := fun h => by
    change (undelimitBlocks _).bind (List.mapM bitDecode) = _
    rw [undelimitBlocks_flatten_delimit]
    exact List.mapM_eq_some_iff_forall₂.2 h
  rw [chainToRaw, hshift, all2_decode (hdec hf) (hdec hft) hPQ]
  rfl

private theorem polyChainToRaw {P : List Bool → List Bool → List Bool → Bool}
    (hP : IsPolyTime fun s =>
      P (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)))
    {C X Z : List Bool → List Bool} (hC : IsPolyTime C) (hX : IsPolyTime X) (hZ : IsPolyTime Z) :
    IsPolyTime fun s => chainToRaw P (C s) (X s) (Z s) :=
  polyAll2 hP hC hX (polyAppend (hX.comp polyAfterFrame) (hZ.comp polyDelimit))

/-! ### The check on raw bit strings -/

-- Two one-bit frames with the same bit, read on `δ(c) δ(a) b`.
private def bitEqRaw (_ a b : List Bool) : Bool := a.headD false == b.headD false

-- A raw row `r = δ(ballot) ++ [b]` against the raw old ballot `v`, read on `δ(C) δ(v) r`: its
-- ballot has `C` entries, and it is marked or its ballot is `v`.
private def rowRaw (C v r : List Bool) : Bool :=
  frameCountEq C (firstFrame r) &&
    ((afterFrame r).headD false || all2 bitEqRaw [] v (firstFrame r))

-- The entry for the candidate `U` of the ballot of a raw row `r` against the bit `f` of a column,
-- read on `δ(U) δ(r) f`.
private def colRaw (U r f : List Bool) : Bool :=
  (frameAt U (firstFrame r)).headD false == f.headD false

-- A raw entry `e = δ(u) f`, read on `δ(δ(R) δ(A) p) e`: `f` is the column of `u` in the rows `R`,
-- with at most `A` approvals, and exactly `A` when `u` is `p`.
private def entryRaw (ctx e : List Bool) : Bool :=
  all2 colRaw (firstFrame e) (firstFrame ctx) (afterFrame e) &&
    !frameLt (firstFrame (afterFrame ctx)) (trueMarks (afterFrame e)) &&
    (!decide (decodeNat (firstFrame e) = decodeNat (afterFrame (afterFrame ctx))) ||
      frameCountEq (firstFrame (afterFrame ctx)) (trueMarks (afterFrame e)))

-- The check on a raw instance `x = δ(c) δ(V) δ(p) k` and a raw certificate `w = δ(R) δ(A) E`.
private def checkRaw (x w : List Bool) : Bool :=
  allF frameCountEq (firstFrame x) (firstFrame (afterFrame x)) &&
    decide (decodeNat (firstFrame (afterFrame (afterFrame x))) < decodeNat (firstFrame x)) &&
    ((firstFrame (afterFrame x)).isEmpty ||
      (all2 rowRaw (firstFrame x) (firstFrame (afterFrame x)) (firstFrame w) &&
        !frameLt (afterFrame (afterFrame (afterFrame x))) (trueMarks (firstFrame w)) &&
        frameCountEq (firstFrame x) (afterFrame (afterFrame w)) &&
        chainToRaw (fun _ e e' => decide (decodeNat (firstFrame e) < decodeNat (firstFrame e')))
          [] (afterFrame (afterFrame w)) (delimit (normalizeNat (firstFrame x))) &&
        allF entryRaw (delimit (firstFrame w) ++ (delimit (firstFrame (afterFrame w)) ++
          firstFrame (afterFrame (afterFrame x)))) (afterFrame (afterFrame w))))

/-! ### The raw check reads the decoded instance -/

private theorem rowRaw_eq {C v r : List Bool} {c : ℕ} {a : List Bool} {row : Row}
    (ec : decodeNat C = c) (hv : bitDecode v = some a) (hr : bitDecode r = some row) :
    rowRaw C v r = rowOk c a row := by
  obtain ⟨W, b⟩ := row
  obtain ⟨hW, hb⟩ := decode_pair_fields hr
  rw [rowRaw, rowOk, frameCountEq_decode hW, ec, bool_eq_of_decode hb, List.headD_cons,
    all2_decode hv hW (Q := fun x y => x == y) fun x y a' b' hx hy => by
      rw [bitEqRaw, bool_eq_of_decode hx, bool_eq_of_decode hy]; rfl,
    decide_length_eq_and_all_zip_beq]

private theorem colRaw_eq {U r f : List Bool} {row : Row} {bit : Bool}
    (hr : bitDecode r = some row) (hf : bitDecode f = some bit) :
    colRaw U r f = (row.1.getD (decodeNat U) false == bit) := by
  obtain ⟨W, b⟩ := row
  rw [colRaw, frameAt_bit (decode_pair_fields hr).1, bool_eq_of_decode hf, List.headD_cons]

private theorem entryRaw_eq {Rr Ar P e : List Bool} {R : List Row} {A p : ℕ} {en : Entry}
    (hR : bitDecode Rr = some R) (eA : decodeNat Ar = A) (ep : decodeNat P = p)
    (he : bitDecode e = some en) :
    entryRaw (delimit Rr ++ (delimit Ar ++ P)) e = entryOk R A p en := by
  obtain ⟨u, f⟩ := en
  obtain ⟨hu, hf⟩ := decode_pair_fields he
  have eu : decodeNat (firstFrame e) = u := Option.some.inj hu
  simp only [entryRaw, firstFrame_delimit, afterFrame_delimit]
  rw [all2_decode hR hf (Q := fun r b => r.1.getD u false == b) fun r b row bit hr hb => by
      rw [colRaw_eq hr hb, eu],
    trueMarks_of_bitDecode_bools hf, frameLt_replicate, frameCountEq_replicate, eA, ← decide_not,
    entryOk]
  simp only [eu, ep, Nat.not_lt]

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : ApprovalBriberyInstance} {T : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some T) : checkRaw x w = check i T := by
  obtain ⟨c, V, p, k⟩ := i
  obtain ⟨R, A, E⟩ := T
  obtain ⟨hC, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hV, hx₂⟩ := decode_pair_fields hx₁
  obtain ⟨hP, hK⟩ := decode_pair_fields hx₂
  obtain ⟨hR, hw₁⟩ := decode_pair_fields hw
  obtain ⟨hA, hE⟩ := decode_pair_fields hw₁
  have ec : decodeNat (firstFrame x) = c := Option.some.inj hC
  have ep : decodeNat (firstFrame (afterFrame (afterFrame x))) = p := Option.some.inj hP
  have ek : decodeNat (afterFrame (afterFrame (afterFrame x))) = k := Option.some.inj hK
  have eA : decodeNat (firstFrame (afterFrame w)) = A := Option.some.inj hA
  have h₁ : allF frameCountEq (firstFrame x) (firstFrame (afterFrame x)) =
      V.all fun v => decide (v.length = c) :=
    allF_decode hV fun v a hv => by rw [frameCountEq_decode hv, ec]
  have h₂ : all2 rowRaw (firstFrame x) (firstFrame (afterFrame x)) (firstFrame w) =
      (decide (V.length = R.length) && (V.zip R).all fun q => rowOk c q.1 q.2) :=
    all2_decode hV hR fun v r a b hv hr => rowRaw_eq ec hv hr
  have h₃ : (!frameLt (afterFrame (afterFrame (afterFrame x))) (trueMarks (firstFrame w))) =
      decide ((R.map Prod.snd).count true ≤ k) := by
    rw [marks_rows hR, frameLt_replicate, ek, ← decide_not]
    simp only [Nat.not_lt]
  have h₄ : frameCountEq (firstFrame x) (afterFrame (afterFrame w)) = decide (E.length = c) := by
    rw [frameCountEq_decode hE, ec]
  have h₆ : allF entryRaw (delimit (firstFrame w) ++ (delimit (firstFrame (afterFrame w)) ++
      firstFrame (afterFrame (afterFrame x)))) (afterFrame (afterFrame w)) =
        E.all (entryOk R A p) :=
    allF_decode hE fun e en he => entryRaw_eq hR eA ep he
  have hz : bitDecode (α := Entry) (delimit (normalizeNat (firstFrame x))) = some (c, []) := by
    have he : delimit (normalizeNat (firstFrame x)) = bitEncode ((c, []) : Entry) := by
      rw [normalizeNat_eq_encode_decode, ec]
      exact (List.append_nil _).symm
    rw [he, bitDecode_bitEncode]
  have h₇ : chainToRaw (fun _ e e' => decide (decodeNat (firstFrame e) < decodeNat (firstFrame e')))
      [] (afterFrame (afterFrame w)) (delimit (normalizeNat (firstFrame x))) =
        chainTo (fun e e' : Entry => decide (e.1 < e'.1)) E (c, []) :=
    chainToRaw_eq hE hz fun b b' a a' hb hb' => by
      rw [Option.some.inj (decode_pair_fields hb).1, Option.some.inj (decode_pair_fields hb').1]
  simp only [checkRaw, check, h₁, ec, ep, isEmpty_decode hV, h₂, h₃, h₄, h₆, h₇]

/-! ### The verifier is polynomial-time -/

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hMarks := isPolyTime_trueMarks
  -- On `δ(c) δ(a) b`: two one-bit frames with the same bit.
  have hBitEq : IsPolyTime fun s => bitEqRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine (· == ·) (polyHead (hA.comp hF)) (polyHead (hA.comp hA))
  -- On `δ(C) δ(v) r`: a row.
  have hRow : IsPolyTime fun s => rowRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.and (polyFrameCountEq hF ((hA.comp hA).comp hF))
      (combine Bool.or (polyHead ((hA.comp hA).comp hA))
        (polyAll2 hBitEq (polyConst []) (hA.comp hF) ((hA.comp hA).comp hF)))
  -- On `δ(U) δ(r) f`: an entry of a column.
  have hCol : IsPolyTime fun s => colRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine (· == ·) (polyHead (polyFrameAt hF ((hA.comp hF).comp hF))) (polyHead (hA.comp hA))
  -- On `δ(ctx) e`: an entry.
  have hEntry : IsPolyTime fun s => entryRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (polyAll2 hCol (hA.comp hF) (hF.comp hF) (hA.comp hA))
      (polyNotB (polyFrameLt ((hF.comp hA).comp hF) ((hA.comp hA).comp hMarks))))
      (combine Bool.or (polyNotB (polyNatEq (hA.comp hF) ((hF.comp hA).comp hA)))
        (polyFrameCountEq ((hF.comp hA).comp hF) ((hA.comp hA).comp hMarks)))
  have hNorm := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  -- On `δ(c) δ(e) e'`: consecutive entries with increasing candidates.
  have hLt : IsPolyTime fun s => decide (decodeNat (firstFrame (firstFrame (afterFrame s))) <
      decodeNat (firstFrame (afterFrame (afterFrame s)))) :=
    polyNatLt ((hA.comp hF).comp hF) ((hA.comp hA).comp hF)
  have hC := hX.comp hF
  have hV := (hX.comp hA).comp hF
  have hP := ((hX.comp hA).comp hA).comp hF
  have hK := ((hX.comp hA).comp hA).comp hA
  have hR := hW.comp hF
  have hAr := (hW.comp hA).comp hF
  have hE := (hW.comp hA).comp hA
  exact combine Bool.and (combine Bool.and (polyAllF (polyFrameCountEq hF hA) hC hV)
      (polyNatLt hP hC))
    (combine Bool.or (hV.comp polyIsEmpty)
      (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
        (polyAll2 hRow hC hV hR)
        (polyNotB (polyFrameLt hK (hR.comp hMarks))))
        (polyFrameCountEq hC hE))
        (polyChainToRaw (P := fun _ e e' =>
            decide (decodeNat (firstFrame e) < decodeNat (firstFrame e')))
          hLt (polyConst []) hE ((hC.comp hNorm).comp polyDelimit)))
        (polyAllF hEntry (polyPack hR (polyPack hAr hP)) hE)))

-- The verifier: the instance and the certificate decode, and the raw check passes. Adapted from
-- the private `verify` of `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := ApprovalBriberyInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

-- Adapted from the private `polyVerify` of
-- `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable ApprovalBriberyInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_list polyDecodable_bool))
      (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list (polyDecodable_prod
      (polyDecodable_list polyDecodable_bool) polyDecodable_bool))
      (polyDecodable_prod polyDecodable_nat (polyDecodable_list (polyDecodable_prod
        polyDecodable_nat (polyDecodable_list polyDecodable_bool))))
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

/-! ### The certificate is short -/

-- Copy of the private `length_encode_list_le` of
-- `CSLibExt.Complexity.NPComplete.EdgeMatchingPuzzle`, which has the statement of the private
-- `list_encode_le` of
-- `CSLibExt.Complexity.Parameterized.PermutationConsensusBlockMedian.Internal.Certificate`; its
-- empty-list case is the one of the private `length_encode_pairs_le` of
-- `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
private theorem length_encode_list_le {α : Type} [BitstringEncoding α] (l : List α) (M : ℕ)
    (h : ∀ a ∈ l, (bitEncode a).length ≤ M) :
    (bitEncode l).length ≤ l.length * (2 * M + 1) := by
  induction l with
  | nil => change (0 : ℕ) ≤ _; exact Nat.zero_le _
  | cons a l ih =>
    have ha := h a (by simp)
    have hl := ih fun b hb => h b (by simp [hb])
    change (delimit (bitEncode a) ++ bitEncode l).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- **The certificate is short.** On an encoding `x` of an instance with voters, a certificate
with one row for each voter, each with `c` entries, at most as many approvals as voters, and `c`
entries with candidates below `c` and one column entry per voter is at most `40 (|x| + 1)²` bits
long. -/
private theorem length_encode_certificate_le {x : List Bool} {c p k : ℕ} {V : List (List Bool)}
    (hx : bitDecode x = some (c, V, p, k)) (hne : V ≠ []) (hV : ∀ v ∈ V, v.length = c)
    {T : Certificate} (hR : T.1.length = V.length) (hRw : ∀ r ∈ T.1, r.1.length = c)
    (hA : T.2.1 ≤ V.length) (hE : T.2.2.length = c)
    (hEe : ∀ e ∈ T.2.2, e.1 < c ∧ e.2.length = V.length) :
    (bitEncode T).length ≤ 40 * (x.length + 1) ^ 2 := by
  obtain ⟨R, A, E⟩ := T
  dsimp only at hR hRw hA hE hEe
  have hn : V.length ≤ x.length :=
    Cslib.Complexity.PolynomialEncoding.decoded_middle_list_length_le hx
  -- The number of candidates is the length of a ballot, which is part of `x`.
  have hc : c ≤ x.length := by
    obtain ⟨hC, hx₁⟩ := decode_pair_fields hx
    have hVr := (decode_pair_fields hx₁).1
    have hsum := sum_le_of_decode List.length
      (fun b a hb => Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hb) hVr
    obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil V hne
    have h₁ : c ≤ (V.map List.length).sum := by
      rw [← hV v hv]
      exact List.le_sum_of_mem (List.mem_map_of_mem hv)
    have h₂ := length_frames x
    have h₃ := length_frames (afterFrame x)
    omega
  have hrow : ∀ r ∈ R, (bitEncode r).length ≤ 6 * c + 2 := by
    intro r hr
    change (delimit (bitEncode r.1) ++ bitEncode r.2).length ≤ _
    simp only [List.length_append, length_delimit, length_bitEncode_bits, hRw r hr]
    change 2 * (3 * c) + 1 + 1 ≤ _
    omega
  have hent : ∀ e ∈ E, (bitEncode e).length ≤ 2 * x.length + 1 + 3 * V.length := by
    intro e he
    obtain ⟨hu, hl⟩ := hEe e he
    have hs : e.1.size ≤ x.length := (Nat.size_le.2 Nat.lt_two_pow_self).trans (by omega)
    change (delimit (bitEncode e.1) ++ bitEncode e.2).length ≤ _
    simp only [List.length_append, length_delimit, length_bitEncode_bits, hl,
      BinaryNatEncoding.length_bitEncode]
    omega
  have hRl := length_encode_list_le R _ hrow
  have hEl := length_encode_list_le E _ hent
  have hAs : A.size ≤ x.length := (Nat.size_le.2 Nat.lt_two_pow_self).trans (by omega)
  rw [hR] at hRl
  rw [hE] at hEl
  change (delimit (bitEncode R) ++ (delimit (bitEncode A) ++ bitEncode E)).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  have h₁ : V.length * (2 * (6 * c + 2) + 1) ≤ x.length * (12 * x.length + 5) :=
    Nat.mul_le_mul hn (by omega)
  have h₂ : c * (2 * (2 * x.length + 1 + 3 * V.length) + 1) ≤ x.length * (10 * x.length + 3) :=
    Nat.mul_le_mul hc (by omega)
  nlinarith

/-- **APPROVAL BRIBERY belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem approvalBribery_mem_NP :
    approvalBriberyDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 40 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := ApprovalBriberyInstance) x with
  | none =>
    simp [approvalBriberyDec, hx, verify]
  | some i =>
    simp only [approvalBriberyDec, hx, decide_eq_true_eq]
    obtain ⟨c, V, p, k⟩ := i
    constructor
    · rintro ⟨hw, hf⟩
      by_cases hne : V = []
      · subst hne
        refine ⟨bitEncode (([], 0, []) : Certificate), ?_, ?_⟩
        · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
            Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
          have : (bitEncode (([], 0, []) : Certificate)).length = 2 := rfl
          have h1 : 1 ≤ (x.length + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
          rw [this]
          omega
        · simp [verify, hx, checkRaw_eq hx (bitDecode_bitEncode _), check_nil hw.2]
      · obtain ⟨T, hT, hR, hRw, hA, hE, hEe⟩ := check_complete hw hf
        refine ⟨bitEncode T, ?_, ?_⟩
        · simpa using length_encode_certificate_le hx hne hw.1 hR hRw hA hE hEe
        · simp [verify, hx, checkRaw_eq hx (bitDecode_bitEncode T), hT]
    · rintro ⟨w, -, hv⟩
      simp only [verify, Bool.and_eq_true] at hv
      obtain ⟨⟨-, hwd⟩, hc⟩ := hv
      obtain ⟨T, hT⟩ := Option.isSome_iff_exists.1 hwd
      rw [checkRaw_eq hx hT] at hc
      exact check_sound hc

end MetaMathlibExt.Complexity.NPComplete.ApprovalBribery

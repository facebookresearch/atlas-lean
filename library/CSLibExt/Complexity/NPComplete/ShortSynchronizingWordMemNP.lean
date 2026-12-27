/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ShortSynchronizingWord
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Computability.DFA

/-!
# SHORT SYNCHRONIZING WORD belongs to NP

The certificate pairs each letter of a reset word of length at most `min m ((n - 1) n²)` with the
states that `0, …, n - 1` have reached after it.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ShortSynchronizingWord

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MaximumWeightConnectedSubgraph (length_encode_list_le)

/-! ### Short reset words -/

section Reset

variable {Q L : Type*}

-- Two copies of an automaton run side by side on one word, as a Mathlib automaton on pairs.
private def pairRun (A : Cslib.FLTS Q L) (s : Q × Q) : DFA L (Q × Q) where
  step p a := (A.tr p.1 a, A.tr p.2 a)
  start := s
  accept := ∅

private theorem pairRun_evalFrom (A : Cslib.FLTS Q L) (s t : Q × Q) (w : List L) :
    (pairRun A s).evalFrom t w = (A.mtr t.1 w, A.mtr t.2 w) := by
  induction w generalizing t with
  | nil => rfl
  | cons a w ih => exact ih _

-- A word merging two states can be shortened below the number of pairs of states: cut a loop
-- of the pair automaton out of a longer one.
private theorem merge_short [Fintype Q] (A : Cslib.FLTS Q L) {p q : Q} {w : List L}
    (hw : A.mtr p w = A.mtr q w) :
    ∃ v : List L, v.length < Fintype.card Q * Fintype.card Q ∧ A.mtr p v = A.mtr q v := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    by_cases hlt : n < Fintype.card Q * Fintype.card Q
    · exact ⟨w, hn ▸ hlt, hw⟩
    · have hle : Fintype.card (Q × Q) ≤ w.length := by
        rw [Fintype.card_prod]
        omega
      obtain ⟨r, a, b, c, rfl, -, hb, ha, hbr, hc⟩ := (pairRun A (p, q)).evalFrom_split hle rfl
      have hac : (pairRun A (p, q)).evalFrom (p, q) (a ++ c) =
          (pairRun A (p, q)).evalFrom (p, q) (a ++ b ++ c) := by
        rw [DFA.evalFrom_of_append, ha, hc]
      rw [pairRun_evalFrom, pairRun_evalFrom, Prod.mk.injEq] at hac
      refine ih (a ++ c).length ?_ (by rw [hac.1, hac.2]; exact hw) rfl
      have hpos := List.length_pos_of_ne_nil hb
      simp only [List.length_append] at hn ⊢
      omega

-- If every two states can be merged, a word of length at most `(|S| - 1) |Q|²` sends a finite set
-- `S` of states to at most one state: merge two of its states at a time.
private theorem collapse_short [Fintype Q] [DecidableEq Q] (A : Cslib.FLTS Q L)
    (hA : ∀ p q : Q, ∃ w : List L, A.mtr p w = A.mtr q w) (S : Finset Q) :
    ∃ w : List L, w.length ≤ (S.card - 1) * (Fintype.card Q * Fintype.card Q) ∧
      (S.image fun s => A.mtr s w).card ≤ 1 := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    by_cases h1 : n ≤ 1
    · exact ⟨[], Nat.zero_le _, Finset.card_image_le.trans (hn ▸ h1)⟩
    · obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
      obtain ⟨u, hu, hpqu⟩ := merge_short A (hA p q).choose_spec
      have hlt : (S.image fun s => A.mtr s u).card < n := by
        rw [← hn]
        refine lt_of_le_of_ne Finset.card_image_le fun h => hpq ?_
        exact Finset.card_image_iff.mp h hp hq hpqu
      obtain ⟨v, hv, hv1⟩ := ih _ hlt _ rfl
      refine ⟨u ++ v, ?_, ?_⟩
      · generalize Fintype.card Q * Fintype.card Q = N at hu hv ⊢
        generalize (S.image fun s => A.mtr s u).card = c at hlt hv
        have hmul : (c - 1 + 1) * N ≤ (n - 1) * N := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.succ_mul] at hmul
        rw [List.length_append]
        omega
      · simpa only [Cslib.FLTS.mtr_append_eq, Finset.image_image, Function.comp_def] using hv1

-- A word sending every state to one state can be taken of length at most `(|Q| - 1) |Q|²`.
private theorem reset_short [Fintype Q] [DecidableEq Q] (A : Cslib.FLTS Q L) {w : List L}
    (hw : (Finset.univ.image fun s => A.mtr s w).card = 1) :
    ∃ v : List L, v.length ≤ (Fintype.card Q - 1) * (Fintype.card Q * Fintype.card Q) ∧
      (Finset.univ.image fun s => A.mtr s v).card = 1 := by
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hw
  have hall (s : Q) : A.mtr s w = c :=
    Finset.mem_singleton.mp (hc ▸ Finset.mem_image_of_mem _ (Finset.mem_univ s))
  obtain ⟨v, hv, hv1⟩ :=
    collapse_short A (fun p q => ⟨w, (hall p).trans (hall q).symm⟩) Finset.univ
  refine ⟨v, by simpa [Finset.card_univ] using hv, le_antisymm hv1 ?_⟩
  have hne : (Finset.univ : Finset Q).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [h] at hw
  exact Finset.card_pos.mpr (hne.image _)

end Reset

/-! ### The checks on decoded certificates -/

-- The states that the states `0, …, n - 1` reach after a word.
private def row (i : ShortSynchronizingWordInstance) (u : List (Fin i.2.1)) : List ℕ :=
  (List.finRange i.1).map fun q => ((automaton i).mtr q u).val

-- Entry `a` of `r` exists and is `s`.
private def lookB (a : ℕ) (r : List ℕ) (s : ℕ) : Bool :=
  decide (a < r.length) && decide (r.getD a 0 = s)

-- `s` indexes a row of the table whose entry `a` is `s'`.
private def cellB (T : List (List ℕ)) (a s s' : ℕ) : Bool :=
  decide (s < T.length) && lookB a (T.getD s []) s'

-- Two lists of equal length related position by position.
private def lockB {α β : Type} (test : α → β → Bool) (l₁ : List α) (l₂ : List β) : Bool :=
  decide (l₁.length = l₂.length) && (l₁.zip l₂).all fun p => test p.1 p.2

-- A constant list.
private def lastB (R : List ℕ) : Bool := R.all fun s => decide (s = R.getD 0 0)

-- A step to the next entry when its letter is below `k`, and the final check otherwise.
private def linkB (k : ℕ) (T : List (List ℕ)) (e e' : ℕ × List ℕ) : Bool :=
  if e'.1 < k then lockB (cellB T e'.1) e.2 e'.2 else lastB e.2

-- The links from `e` along the rest of the certificate, ending with the final check.
private def walkB (k : ℕ) (T : List (List ℕ)) : ℕ × List ℕ → List (ℕ × List ℕ) → Bool
  | e, [] => lastB e.2
  | e, e' :: C => linkB k T e e' && walkB k T e' C

-- The instance is well formed: `T` has `n` rows of `k` states each.
private def wellB (i : ShortSynchronizingWordInstance) : Bool :=
  decide (i.2.2.1.length = i.1) &&
    i.2.2.1.all fun r => decide (r.length = i.2.1) && r.all fun s => decide (s < i.1)

-- Every check of the verifier, on a decoded instance and certificate.
private def certB (i : ShortSynchronizingWordInstance) (C : List (ℕ × List ℕ)) : Bool :=
  wellB i && (decide (0 < i.1) && (!decide (i.2.2.2 < C.length) &&
    (C.all (fun e => decide (e.1 < i.2.1)) &&
      (if decide (C.length = 0) then decide (i.1 = 1) else
        lockB (lookB (C.getD 0 (0, [])).1) i.2.2.1 (C.getD 0 (0, [])).2 &&
          lockB (linkB i.2.1 i.2.2.1) C (C.tail ++ [(i.2.1, [])])))))

-- The certificate of a word `v` read after `u`.
private def cert (i : ShortSynchronizingWordInstance) :
    List (Fin i.2.1) → List (Fin i.2.1) → List (ℕ × List ℕ)
  | _, [] => []
  | u, a :: v => (a.val, row i (u ++ [a])) :: cert i (u ++ [a]) v

/-! ### What the checks mean -/

private theorem wellB_iff (i : ShortSynchronizingWordInstance) : wellB i = true ↔ WellFormed i := by
  simp [wellB, WellFormed, List.all_eq_true]

-- A lockstep check against a list indexed by the states.
private theorem lockB_map_iff {α : Type} {n : ℕ} (test : α → ℕ → Bool) (h : Fin n → α)
    (g : Fin n → ℕ) (R : List ℕ) (hg : ∀ q s, test (h q) s = true ↔ g q = s) :
    lockB test ((List.finRange n).map h) R = true ↔ R = (List.finRange n).map g := by
  have hzip (l₁ : List α) (l₂ : List ℕ) :
      lockB test l₁ l₂ = true ↔ List.Forall₂ (fun a b => test a b = true) l₁ l₂ := by
    simp [lockB, List.forall₂_iff_zip, List.all_eq_true]
  rw [hzip, List.forall₂_map_left_iff, eq_comm, ← List.forall₂_eq_eq_eq,
    List.forall₂_map_left_iff]
  exact ⟨fun hf => hf.imp fun q s hq => (hg q s).mp hq,
    fun hf => hf.imp fun q s hq => (hg q s).mpr hq⟩

section Table

variable {i : ShortSynchronizingWordInstance}

-- On a well-formed table the transition is the table entry, and both are states.
private theorem tr_val (hw : WellFormed i) (q : Fin i.1) (a : Fin i.2.1) :
    ((automaton i).tr q a).val = (i.2.2.1.getD q.val []).getD a.val 0 ∧
      a.val < (i.2.2.1.getD q.val []).length ∧ q.val < i.2.2.1.length := by
  obtain ⟨hlen, hrows⟩ := hw
  have hq : q.val < i.2.2.1.length := by rw [hlen]; exact q.isLt
  have hm : i.2.2.1.getD q.val [] ∈ i.2.2.1 := by
    rw [List.getD_eq_getElem _ _ hq]
    exact List.getElem_mem _
  obtain ⟨hl, hlt⟩ := hrows _ hm
  have ha : a.val < (i.2.2.1.getD q.val []).length := by rw [hl]; exact a.isLt
  have he : (i.2.2.1.getD q.val []).getD a.val 0 < i.1 := by
    rw [List.getD_eq_getElem _ _ ha]
    exact hlt _ (List.getElem_mem _)
  exact ⟨Nat.mod_eq_of_lt he, ha, hq⟩

private theorem step_iff (hw : WellFormed i) (u : List (Fin i.2.1)) {a : ℕ} (ha : a < i.2.1)
    (R : List ℕ) : lockB (cellB i.2.2.1 a) (row i u) R = true ↔ R = row i (u ++ [⟨a, ha⟩]) := by
  refine lockB_map_iff _ _ _ R fun q s => ?_
  obtain ⟨htr, hlen, hq⟩ := tr_val hw ((automaton i).mtr q u) ⟨a, ha⟩
  dsimp only at htr hlen
  rw [Cslib.FLTS.mtr_concat_eq, htr]
  unfold cellB lookB
  rw [decide_eq_true hq, decide_eq_true hlen, Bool.true_and, Bool.true_and, decide_eq_true_iff]

private theorem first_iff (hw : WellFormed i) {a : ℕ} (ha : a < i.2.1) (R : List ℕ) :
    lockB (lookB a) i.2.2.1 R = true ↔ R = row i [⟨a, ha⟩] := by
  have hT : i.2.2.1 = (List.finRange i.1).map fun q => i.2.2.1.getD q.val [] := by
    refine List.ext_getElem (by simp [hw.1]) fun j h₁ h₂ => ?_
    simp [List.getElem?_eq_getElem h₁]
  rw [hT]
  refine lockB_map_iff _ _ _ R fun q s => ?_
  obtain ⟨htr, hlen, -⟩ := tr_val hw q ⟨a, ha⟩
  dsimp only at htr hlen
  change _ ↔ ((automaton i).tr q ⟨a, ha⟩).val = s
  rw [htr]
  unfold lookB
  rw [decide_eq_true hlen, Bool.true_and, decide_eq_true_iff]

private theorem last_iff (u : List (Fin i.2.1)) :
    lastB (row i u) = true ↔ ∀ p q, (automaton i).mtr p u = (automaton i).mtr q u := by
  rcases Nat.eq_zero_or_pos i.1 with h0 | hn
  · have hR : row i u = [] := by simp [row, h0]
    simp only [hR, lastB, List.all_nil, true_iff]
    intro p
    exact absurd p.isLt (by omega)
  · have hR : (row i u).getD 0 0 = ((automaton i).mtr ⟨0, hn⟩ u).val := by
      rw [List.getD_eq_getElem _ _ (by simpa [row] using hn)]
      simp [row]
    unfold lastB
    rw [hR]
    simp only [List.all_eq_true, decide_eq_true_eq, row, List.mem_map,
      List.mem_finRange, true_and, forall_exists_index, forall_apply_eq_imp_iff]
    constructor
    · intro h p q
      exact Fin.ext ((h p).trans (h q).symm)
    · intro h p
      rw [h p ⟨0, hn⟩]

private theorem walk_sound (hw : WellFormed i) :
    ∀ (C : List (ℕ × List ℕ)) (u : List (Fin i.2.1)) (e : ℕ × List ℕ), e.2 = row i u →
      (∀ e' ∈ C, e'.1 < i.2.1) → walkB i.2.1 i.2.2.1 e C = true →
        ∃ v : List (Fin i.2.1), v.length = C.length ∧
          ∀ p q, (automaton i).mtr p (u ++ v) = (automaton i).mtr q (u ++ v)
  | [], u, e, he, _, h => ⟨[], rfl, by simpa [walkB, he, last_iff] using h⟩
  | e' :: C, u, e, he, hl, h => by
    have ha := hl e' List.mem_cons_self
    simp only [walkB, Bool.and_eq_true, linkB, ha, ite_true] at h
    obtain ⟨hstep, hrest⟩ := h
    rw [he, step_iff hw u ha] at hstep
    obtain ⟨v, hv, hall⟩ := walk_sound hw C (u ++ [⟨e'.1, ha⟩]) e' hstep
      (fun x hx => hl x (List.mem_cons_of_mem _ hx)) hrest
    exact ⟨⟨e'.1, ha⟩ :: v, by simp [hv], by simpa using hall⟩

private theorem walk_complete (hw : WellFormed i) :
    ∀ (v u : List (Fin i.2.1)) (b : ℕ),
      (∀ p q, (automaton i).mtr p (u ++ v) = (automaton i).mtr q (u ++ v)) →
        walkB i.2.1 i.2.2.1 (b, row i u) (cert i u v) = true
  | [], u, b, h => by simpa [walkB, cert, last_iff] using h
  | a :: v, u, b, h => by
    simp only [cert, walkB, Bool.and_eq_true, linkB, a.isLt, ite_true]
    exact ⟨(step_iff hw u a.isLt _).mpr rfl, walk_complete hw v (u ++ [a]) a.val (by simpa using h)⟩

end Table

private theorem lock_shift_cons (k : ℕ) (T : List (List ℕ)) (e : ℕ × List ℕ)
    (C : List (ℕ × List ℕ)) :
    lockB (linkB k T) (e :: C) ((e :: C).tail ++ [(k, [])]) = walkB k T e C := by
  induction C generalizing e with
  | nil => simp [lockB, linkB, walkB]
  | cons e' C ih =>
    have h := ih e'
    simp only [lockB, List.tail_cons, List.cons_append, List.zip_cons_cons, List.all_cons,
      List.length_cons, List.length_append] at h ⊢
    simp only [walkB, ← h]
    simp

private theorem cert_length (i : ShortSynchronizingWordInstance) :
    ∀ u v : List (Fin i.2.1), (cert i u v).length = v.length
  | _, [] => rfl
  | u, _ :: v => by simp [cert, cert_length i _ v]

private theorem cert_letters (i : ShortSynchronizingWordInstance) :
    ∀ (u v : List (Fin i.2.1)), ∀ e ∈ cert i u v, e.1 < i.2.1
  | _, [] => by simp [cert]
  | u, a :: v => by
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact a.isLt
    · exact cert_letters i _ v e he

private theorem cert_rows (i : ShortSynchronizingWordInstance) :
    ∀ (u v : List (Fin i.2.1)), ∀ e ∈ cert i u v, ∃ u', e.2 = row i u'
  | _, [] => by simp [cert]
  | u, a :: v => by
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨_, rfl⟩
    · exact cert_rows i _ v e he

private theorem certB_sound {i : ShortSynchronizingWordInstance} {C : List (ℕ × List ℕ)}
    (h : certB i C = true) :
    WellFormed i ∧ ShortSynchronizingWordFeasible i := by
  simp only [certB, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
    decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨hwB, hn, hm, hl, hrest⟩ := h
  have hw := (wellB_iff i).mp hwB
  obtain ⟨τ, hτ, hall⟩ : ∃ τ : List (Fin i.2.1), τ.length ≤ i.2.2.2 ∧
      ∀ p, (automaton i).mtr p τ = (automaton i).mtr ⟨0, hn⟩ τ := by
    cases C with
    | nil =>
      simp only [List.length_nil, ite_true, decide_eq_true_eq] at hrest
      refine ⟨[], Nat.zero_le _, fun p => Fin.ext ?_⟩
      have := p.isLt
      simp only [Cslib.FLTS.mtr_nil_eq]
      omega
    | cons e C =>
      simp only [List.length_cons, Nat.add_one_ne_zero, ite_false,
        List.getD_cons_zero, Bool.and_eq_true] at hrest
      obtain ⟨hfirst, hchain⟩ := hrest
      have ha := hl e List.mem_cons_self
      rw [first_iff hw ha] at hfirst
      rw [lock_shift_cons] at hchain
      obtain ⟨v, hv, hall⟩ := walk_sound hw C [⟨e.1, ha⟩] e hfirst
        (fun x hx => hl x (List.mem_cons_of_mem _ hx)) hchain
      exact ⟨⟨e.1, ha⟩ :: v, by simpa [hv] using hm, fun p => hall p _⟩
  exact ⟨hw, τ, hτ, Finset.card_eq_one.mpr ⟨_, (Finset.image_congr fun p _ => hall p).trans
    (Finset.image_const ⟨⟨0, hn⟩, Finset.mem_univ _⟩ _)⟩⟩

private theorem certB_complete {i : ShortSynchronizingWordInstance} (hw : WellFormed i)
    {τ : List (Fin i.2.1)} (hτ : τ.length ≤ i.2.2.2)
    (hreset : (Finset.univ.image fun s => (automaton i).mtr s τ).card = 1) :
    certB i (cert i [] τ) = true := by
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hreset
  have hm (s : Fin i.1) : (automaton i).mtr s τ = c :=
    Finset.mem_singleton.mp (hc ▸ Finset.mem_image_of_mem _ (Finset.mem_univ s))
  have hall (p q : Fin i.1) : (automaton i).mtr p τ = (automaton i).mtr q τ := by
    rw [hm p, hm q]
  have hn : 0 < i.1 := c.pos
  simp only [certB, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
    decide_eq_true_eq, List.all_eq_true, cert_length]
  refine ⟨(wellB_iff i).mpr hw, hn, hτ, cert_letters i [] τ, ?_⟩
  cases τ with
  | nil =>
    simp only [List.length_nil, ite_true, decide_eq_true_eq]
    by_contra h1
    have := hall ⟨0, hn⟩ ⟨1, by omega⟩
    simp [Fin.ext_iff] at this
  | cons a τ =>
    simp only [List.length_cons, Nat.add_one_ne_zero, ite_false,
      cert, List.getD_cons_zero, List.nil_append, Bool.and_eq_true]
    refine ⟨(first_iff hw a.isLt _).mpr rfl, ?_⟩
    rw [lock_shift_cons]
    exact walk_complete hw τ [a] a.val (by simpa using hall)

/-! ### The verifier on bit strings -/

-- `linkB` on raw frames; the context is the alphabet size followed by the table.
private def linkR (c e e' : List Bool) : Bool :=
  if decide (decodeNat (firstFrame e') < decodeNat (firstFrame c)) then
    all2 (fun d s s' => frameLt s (firstFrame d) &&
        (frameLt (afterFrame d) (frameAt s (firstFrame d)) &&
          decide (decodeNat (frameAt (afterFrame d) (frameAt s (firstFrame d))) = decodeNat s')))
      (delimit (afterFrame c) ++ firstFrame e') (afterFrame e) (afterFrame e')
  else
    allF (fun r s => decide (decodeNat s = decodeNat r)) (frameAt [] (afterFrame e)) (afterFrame e)

private def checkRaw (x w : List Bool) : Bool :=
  let N := firstFrame x
  let K := firstFrame (afterFrame x)
  let T := firstFrame (afterFrame (afterFrame x))
  let M := afterFrame (afterFrame (afterFrame x))
  let e := frameAt [] w
  ((bitDecode (α := ShortSynchronizingWordInstance) x).isSome &&
    (bitDecode (α := List (ℕ × List ℕ)) w).isSome) &&
  ((frameCountEq N T && allF (fun c r => frameCountEq (afterFrame c) r &&
      allF (fun B s => decide (decodeNat s < decodeNat B)) (firstFrame c) r) (delimit N ++ K) T) &&
    (decide (decodeNat [] < decodeNat N) && (!frameLt M w &&
      (allF (fun K e => decide (decodeNat (firstFrame e) < decodeNat K)) K w &&
      (if frameCountEq [] w then decide (decodeNat N = decodeNat [true]) else
        all2 (fun a r s => frameLt a r && decide (decodeNat (frameAt a r) = decodeNat s))
            (firstFrame e) T (afterFrame e) &&
          all2 linkR (delimit K ++ T) w (afterFrame w ++ delimit (delimit K)))))))

/-! ### The verifier computes the checks on decoded certificates -/

private theorem cell_eq {T : List Bool} {Tv : List (List ℕ)} (hT : bitDecode T = some Tv)
    (a s s' : List Bool) :
    (frameLt s T && (frameLt a (frameAt s T) &&
      decide (decodeNat (frameAt a (frameAt s T)) = decodeNat s'))) =
      cellB Tv (decodeNat a) (decodeNat s) (decodeNat s') := by
  unfold cellB lookB
  rw [frameLt_decode hT]
  by_cases hs : decodeNat s < Tv.length
  · have hrow : bitDecode (α := List ℕ) (frameAt s T) = some Tv[decodeNat s] :=
      frameAt_decode hT hs
    rw [frameLt_decode hrow, List.getD_eq_getElem _ _ hs]
    by_cases ha : decodeNat a < Tv[decodeNat s].length
    · rw [List.getD_eq_getElem _ _ ha,
        show decodeNat (frameAt a (frameAt s T)) = Tv[decodeNat s][decodeNat a] from
          Option.some.inj (frameAt_decode hrow ha)]
    · simp [ha]
  · simp [hs]

-- The remaining frames of a nonempty certificate, followed by the sentinel frame `δ(δ(K))`.
private theorem shifted_decode {w K : List Bool} {C : List (ℕ × List ℕ)}
    (hw : bitDecode w = some C) (hC : C ≠ []) :
    bitDecode (α := List (ℕ × List ℕ)) (afterFrame w ++ delimit (delimit K)) =
      some (C.tail ++ [(decodeNat K, [])]) := by
  change (undelimitBlocks w).bind (List.mapM bitDecode) = some C at hw
  obtain ⟨bs, hbs, hmap⟩ := Option.bind_eq_some_iff.mp hw
  obtain ⟨e, C, rfl⟩ := List.exists_cons_of_ne_nil hC
  cases List.mapM_eq_some_iff_forall₂.mp hmap with
  | @cons b _ bs _ _ hF =>
    have hsent : bitDecode (α := ℕ × List ℕ) (delimit K) = some (decodeNat K, []) := by
      rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
        ← List.append_nil (delimit K), undelimit_delimit]
      rfl
    rw [blocks_decode_sound hbs, List.map_cons, List.flatten_cons, afterFrame_delimit,
      List.tail_cons]
    change (undelimitBlocks _).bind (List.mapM bitDecode) = _
    rw [show (bs.map delimit).flatten ++ delimit (delimit K) =
        ((bs ++ [delimit K]).map delimit).flatten by simp,
      undelimitBlocks_flatten_delimit, Option.bind_some, List.mapM_append,
      List.mapM_eq_some_iff_forall₂.mpr hF]
    simp [hsent]

private theorem chain_eq {K T w : List Bool} {Tv : List (List ℕ)} {C : List (ℕ × List ℕ)}
    (hT : bitDecode T = some Tv) (hw : bitDecode w = some C) (hC : C ≠ []) :
    all2 linkR (delimit K ++ T) w (afterFrame w ++ delimit (delimit K)) =
      lockB (linkB (decodeNat K) Tv) C (C.tail ++ [(decodeNat K, [])]) := by
  rw [all2_decode hw (shifted_decode hw hC) (Q := linkB (decodeNat K) Tv) ?_]
  · rfl
  rintro e e' ⟨a, R⟩ ⟨a', R'⟩ he he'
  obtain ⟨-, hR⟩ := decode_pair_fields he
  obtain ⟨ha', hR'⟩ := decode_pair_fields he'
  have ea' : decodeNat (firstFrame e') = a' := Option.some.inj ha'
  have hstep : all2 (fun d s s' => frameLt s (firstFrame d) &&
      (frameLt (afterFrame d) (frameAt s (firstFrame d)) &&
        decide (decodeNat (frameAt (afterFrame d) (frameAt s (firstFrame d))) = decodeNat s')))
      (delimit T ++ firstFrame e') (afterFrame e) (afterFrame e') = lockB (cellB Tv a') R R' := by
    rw [all2_decode hR hR' (Q := fun s s' => cellB Tv a' s s') fun s s' sv sv' hs hs' => by
      simp only [firstFrame_delimit, afterFrame_delimit]
      rw [cell_eq hT, ea', show decodeNat s = sv from Option.some.inj hs,
        show decodeNat s' = sv' from Option.some.inj hs']]
    rfl
  have hlast : allF (fun r s => decide (decodeNat s = decodeNat r)) (frameAt [] (afterFrame e))
      (afterFrame e) = lastB R := by
    unfold lastB
    rw [allF_decode (Q := fun s => decide (s = decodeNat (frameAt [] (afterFrame e)))) hR
      (fun b s hb => by rw [show decodeNat b = s from Option.some.inj hb])]
    cases R with
    | nil => rfl
    | cons s₀ R =>
      have h : bitDecode (α := ℕ) (frameAt [] (afterFrame e)) = some s₀ :=
        frameAt_decode (j := []) hR (by simp [show decodeNat [] = 0 from rfl])
      rw [show decodeNat (frameAt [] (afterFrame e)) = s₀ from Option.some.inj h]
      rfl
  unfold linkR linkB
  simp only [firstFrame_delimit, afterFrame_delimit, ea', hstep, hlast]
  by_cases h : a' < decodeNat K <;> simp [h]

private theorem first_eq {T w : List Bool} {Tv : List (List ℕ)} {C : List (ℕ × List ℕ)}
    (hT : bitDecode T = some Tv) (hw : bitDecode w = some C) (hC : C ≠ []) :
    all2 (fun a r s => frameLt a r && decide (decodeNat (frameAt a r) = decodeNat s))
        (firstFrame (frameAt [] w)) T (afterFrame (frameAt [] w)) =
      lockB (lookB (C.getD 0 (0, [])).1) Tv (C.getD 0 (0, [])).2 := by
  obtain ⟨⟨a, R⟩, C, rfl⟩ := List.exists_cons_of_ne_nil hC
  have he : bitDecode (α := ℕ × List ℕ) (frameAt [] w) = some (a, R) :=
    frameAt_decode (j := []) hw (by simp [show decodeNat [] = 0 from rfl])
  obtain ⟨ha, hR⟩ := decode_pair_fields he
  rw [all2_decode hT hR (Q := lookB (decodeNat (firstFrame (frameAt [] w)))) ?_,
    show decodeNat (firstFrame (frameAt [] w)) = a from Option.some.inj ha]
  · rfl
  intro r s rv sv hr hs
  unfold lookB
  rw [frameLt_decode hr, show decodeNat s = sv from Option.some.inj hs]
  by_cases hj : decodeNat (firstFrame (frameAt [] w)) < rv.length
  · rw [List.getD_eq_getElem _ _ hj,
      show decodeNat (frameAt (firstFrame (frameAt [] w)) r) =
        rv[decodeNat (firstFrame (frameAt [] w))] from Option.some.inj (frameAt_decode hr hj)]
  · simp [hj]

private theorem well_eq {N K T : List Bool} {i : ShortSynchronizingWordInstance}
    (hN : decodeNat N = i.1) (hK : decodeNat K = i.2.1) (hT : bitDecode T = some i.2.2.1) :
    (frameCountEq N T && allF (fun c r => frameCountEq (afterFrame c) r &&
      allF (fun B s => decide (decodeNat s < decodeNat B)) (firstFrame c) r) (delimit N ++ K) T) =
      wellB i := by
  unfold wellB
  rw [frameCountEq_decode hT, hN,
    allF_decode (Q := fun r => decide (r.length = i.2.1) && r.all fun s => decide (s < i.1)) hT]
  intro b r hb
  rw [firstFrame_delimit, afterFrame_delimit, frameCountEq_decode hb, hK,
    allF_decode (Q := fun s => decide (s < i.1)) hb fun b' s hb' => by
      rw [hN, show decodeNat b' = s from Option.some.inj hb']]

private theorem checkRaw_eq {x w : List Bool} {i : ShortSynchronizingWordInstance}
    {C : List (ℕ × List ℕ)}
    (hx : bitDecode x = some i) (hw : bitDecode w = some C) : checkRaw x w = certB i C := by
  obtain ⟨n, k, T, m⟩ := i
  obtain ⟨hN, hx₂⟩ := decode_pair_fields hx
  obtain ⟨hK, hx₃⟩ := decode_pair_fields hx₂
  obtain ⟨hT, hM⟩ := decode_pair_fields hx₃
  have eN : decodeNat (firstFrame x) = n := Option.some.inj hN
  have eK : decodeNat (firstFrame (afterFrame x)) = k := Option.some.inj hK
  have eM : decodeNat (afterFrame (afterFrame (afterFrame x))) = m := Option.some.inj hM
  have hz : frameCountEq [] w = decide (C.length = 0) := by
    rw [frameCountEq_decode hw]
    rfl
  have hl : allF (fun K e => decide (decodeNat (firstFrame e) < decodeNat K))
      (firstFrame (afterFrame x)) w = C.all fun e => decide (e.1 < k) :=
    allF_decode hw fun e ev he => by
      obtain ⟨ha, -⟩ := decode_pair_fields (x := e) (a := ev.1) (b := ev.2) he
      rw [show decodeNat (firstFrame e) = ev.1 from Option.some.inj ha, eK]
  unfold checkRaw certB
  simp only [hx, hw, Option.isSome_some, Bool.true_and,
    well_eq (i := (n, k, T, m)) eN eK hT, hl, frameLt_decode hw, hz,
    show decodeNat [] = 0 from rfl, show decodeNat [true] = 1 from rfl, eN, eM]
  by_cases hC : C = []
  · subst hC
    simp
  · have h0 : decide (C.length = 0) = false := by simpa using hC
    simp only [h0, Bool.false_eq_true, ↓reduceIte]
    rw [first_eq hT hw hC, chain_eq hT hw hC, eK]

/-! ### Polynomial time -/

private theorem polyLink : IsPolyTime fun x =>
    linkR (firstFrame x) (firstFrame (afterFrame x)) (afterFrame (afterFrame x)) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have he := a.comp f
  have he' := a.comp a
  have hrow := polyFrameAt he (f.comp f)
  have hcell := combine Bool.and (polyFrameLt he (f.comp f))
    (combine Bool.and (polyFrameLt (f.comp a) hrow) (polyNatEq (polyFrameAt (f.comp a) hrow) he'))
  exact polyIteB (polyNatLt (he'.comp f) (f.comp f))
    (polyAll2 (P := fun d s s' => frameLt s (firstFrame d) &&
        (frameLt (afterFrame d) (frameAt s (firstFrame d)) &&
          decide (decodeNat (frameAt (afterFrame d) (frameAt s (firstFrame d))) = decodeNat s')))
      hcell (polyPack (f.comp a) (he'.comp f)) (he.comp a) (he'.comp a))
    (polyAllF (P := fun r s => decide (decodeNat s = decodeNat r)) (polyNatEq a f)
      (polyFrameAt (polyConst []) (he.comp a)) (he.comp a))

private theorem polyCheckRaw {X W : List Bool → List Bool} (hx : IsPolyTime X)
    (hw : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have hN := hx.comp f
  have hK := (hx.comp a).comp f
  have hT := ((hx.comp a).comp a).comp f
  have hM := ((hx.comp a).comp a).comp a
  have hnat := polyDecodable_nat
  have hlist := polyDecodable_list hnat
  have hi := polyDecodable_prod hnat
    (polyDecodable_prod hnat (polyDecodable_prod (polyDecodable_list hlist) hnat))
  have hc := polyDecodable_list (polyDecodable_prod hnat hlist)
  have he := polyFrameAt (polyConst []) hw
  have hwell := combine Bool.and (polyFrameCountEq hN hT)
    (polyAllF (P := fun c r => frameCountEq (afterFrame c) r &&
        allF (fun B s => decide (decodeNat s < decodeNat B)) (firstFrame c) r)
      (combine Bool.and (polyFrameCountEq (f.comp a) a)
        (polyAllF (P := fun B s => decide (decodeNat s < decodeNat B)) (polyNatLt a f)
          (f.comp f) a))
      (polyPack hN hK) hT)
  have hletters := polyAllF (P := fun K e => decide (decodeNat (firstFrame e) < decodeNat K))
    (polyNatLt (a.comp f) f) hK hw
  have hfirst := polyAll2
    (P := fun a r s => frameLt a r && decide (decodeNat (frameAt a r) = decodeNat s))
    (combine Bool.and (polyFrameLt f (a.comp f)) (polyNatEq (polyFrameAt f (a.comp f)) (a.comp a)))
    (he.comp f) hT (he.comp a)
  have hchain := polyAll2 polyLink (polyPack hK hT) hw
    (StreamScan.polyAppend (hw.comp a)
      ((hK.comp StreamScan.polyDelimit).comp StreamScan.polyDelimit))
  refine combine Bool.and (combine Bool.and (hi _ hx) (hc _ hw)) ?_
  exact combine Bool.and hwell (combine Bool.and (polyNatLt (polyConst []) hN)
    (combine Bool.and (polyNotB (polyFrameLt hM hw)) (combine Bool.and hletters
      (polyIteB (polyFrameCountEq (polyConst []) hw) (polyNatEq hN (polyConst [true]))
        (combine Bool.and hfirst hchain)))))

/-! ### The size of the certificate -/

private theorem cert_size {x : List Bool} {i : ShortSynchronizingWordInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) (hn : 0 < i.1) {τ : List (Fin i.2.1)}
    (hτ : τ.length ≤ (i.1 - 1) * (i.1 * i.1)) :
    (bitEncode (cert i [] τ)).length ≤ 9 * (x.length + 1) ^ 5 := by
  obtain ⟨n, k, T, m⟩ := i
  obtain ⟨-, hx₂⟩ := decode_pair_fields hx
  obtain ⟨-, hx₃⟩ := decode_pair_fields hx₂
  obtain ⟨hT, -⟩ := decode_pair_fields hx₃
  have hTx : (firstFrame (afterFrame (afterFrame x))).length ≤ x.length := by
    have h1 := length_frames (afterFrame (afterFrame x))
    have h2 := length_afterFrame_le (afterFrame x)
    have h3 := length_afterFrame_le x
    omega
  have hnx : n ≤ x.length := by
    have := decoded_list_length_le hT
    have := hw.1
    simp only at this
    omega
  have hkx : k ≤ x.length := by
    have hsum := sum_le_of_decode List.length (fun b a hb => decoded_list_length_le hb) hT
    have hmem : T[0]'(by rw [hw.1]; exact hn) ∈ T := List.getElem_mem _
    have hk := (hw.2 _ hmem).1
    have := List.le_sum_of_mem (List.mem_map_of_mem (f := List.length) hmem)
    simp only at hk
    omega
  have helem : ∀ e ∈ cert (n, k, T, m) [] τ,
      (bitEncode e).length ≤ 2 * x.length + 1 + x.length * (2 * x.length + 1) := by
    intro e he
    obtain ⟨u, hu⟩ := cert_rows _ [] τ e he
    have ha := cert_letters _ [] τ e he
    have hsz : e.1.size ≤ x.length :=
      Nat.size_le.mpr (lt_of_lt_of_le ha (hkx.trans (Nat.lt_two_pow_self).le))
    have hR : (bitEncode e.2).length ≤ x.length * (2 * x.length + 1) := by
      refine (bounded_nat_list_encode_length_le e.2 n ?_ ?_).trans ?_
      · simp [hu, row]
      · intro s hs
        rw [hu] at hs
        obtain ⟨q, -, rfl⟩ := List.mem_map.mp hs
        exact ((automaton _).mtr q u).isLt
      · exact Nat.mul_le_mul hnx (by omega)
    have he' : bitEncode e = delimit (bitEncode e.1) ++ bitEncode e.2 := rfl
    rw [he', List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    omega
  have hC : (cert (n, k, T, m) [] τ).length ≤ (x.length + 1) ^ 3 := by
    rw [cert_length]
    calc τ.length ≤ (n - 1) * (n * n) := hτ
      _ ≤ (x.length + 1) * ((x.length + 1) * (x.length + 1)) :=
        Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
      _ = (x.length + 1) ^ 3 := by ring
  have hB : 2 * (2 * x.length + 1 + x.length * (2 * x.length + 1)) + 1 ≤
      9 * (x.length + 1) ^ 2 := by
    nlinarith
  calc (bitEncode (cert (n, k, T, m) [] τ)).length
      ≤ (cert (n, k, T, m) [] τ).length *
          (2 * (2 * x.length + 1 + x.length * (2 * x.length + 1)) + 1) :=
        length_encode_list_le _ _ helem
    _ ≤ (x.length + 1) ^ 3 * (9 * (x.length + 1) ^ 2) := Nat.mul_le_mul hC hB
    _ = 9 * (x.length + 1) ^ 5 := by ring

/-- **SHORT SYNCHRONIZING WORD belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem shortSynchronizingWord_mem_NP :
    shortSynchronizingWordDec ∈ Cslib.Complexity.NP := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  refine ⟨Polynomial.C 9 * (Polynomial.X + 1) ^ 5, fun q => checkRaw q.1 q.2,
    polyFromRaw (polyCheckRaw (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)) fun q => ?_,
    fun x => ?_⟩
  · -- The pair `(x, w)` is encoded as `δ(x̂) ŵ`, where `x̂` and `ŵ` frame the bits of `x` and `w`.
    change checkRaw (StreamScan.unframeBits (firstFrame (delimit (bitEncode q.1) ++ bitEncode q.2)))
      (StreamScan.unframeBits (afterFrame (delimit (bitEncode q.1) ++ bitEncode q.2))) = _
    rw [firstFrame_delimit, afterFrame_delimit, StreamScan.unframeBits_encode,
      StreamScan.unframeBits_encode]
  cases hx : bitDecode (α := ShortSynchronizingWordInstance) x with
  | none => simp [shortSynchronizingWordDec, checkRaw, hx]
  | some i =>
    simp only [shortSynchronizingWordDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, τ, hτ, hreset⟩
      have hn : 0 < i.1 := (Finset.card_eq_one.mp hreset).choose.pos
      obtain ⟨v, hv, hvreset⟩ := reset_short (automaton i) hreset
      simp only [Fintype.card_fin] at hv
      obtain ⟨σ, hσm, hσn, hσreset⟩ : ∃ σ : List (Fin i.2.1), σ.length ≤ i.2.2.2 ∧
          σ.length ≤ (i.1 - 1) * (i.1 * i.1) ∧
          (Finset.univ.image fun s => (automaton i).mtr s σ).card = 1 := by
        by_cases hle : τ.length ≤ (i.1 - 1) * (i.1 * i.1)
        · exact ⟨τ, hτ, hle, hreset⟩
        · exact ⟨v, by omega, hv, hvreset⟩
      refine ⟨bitEncode (cert i [] σ), by simpa using cert_size hx hw hn hσn, ?_⟩
      rw [checkRaw_eq hx (bitDecode_bitEncode _)]
      exact certB_complete hw hσm hσreset
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := List (ℕ × List ℕ)) w with
      | none => simp [checkRaw, hw] at hv
      | some C => exact certB_sound (checkRaw_eq hx hw ▸ hv)

end MetaMathlibExt.Complexity.NPComplete.ShortSynchronizingWord

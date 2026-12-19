/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoProcessorPrecedenceSchedulingLengthsOneTwoDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.OfFn

/-!
# NP membership for two processors and task lengths one and two

The certificate gives each task a positive tag and a closed interval of integer slots, in
input order. Strictly increasing tags distinguish even tasks with identical intervals. For a
unit task the endpoints coincide. For length two the right endpoint may be any slot strictly
after the start, so the interval contains both occupied slots. This lets the verifier use
only binary comparisons. A witness built from a schedule uses the exact last occupied slot.

Three intervals have a common slot iff none ends before another starts. Checking every triple
of distinct tags therefore enforces the processor bound without iterating to the deadline.
The edge checks also enforce transitivity; strict increase of start times rules out loops.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorPrecedenceSchedulingLengthsOneTwo

open PrecedenceConstrainedScheduling (PrecedenceConstrainedSchedulingInstance
  PrecedenceConstrainedSchedulingFeasible Task taskLength Prec running)
open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Input := PrecedenceConstrainedSchedulingInstance
private abbrev Entry := ℕ × ℕ × ℕ
private abbrev Bits := List Bool

private def fits (D l : ℕ) (e : Entry) : Bool :=
  decide (0 < e.1) && decide (e.2.2 < D) &&
    ((decide (l = 1) && decide (e.2.1 = e.2.2)) || (decide (l = 2) && decide (e.2.1 < e.2.2)))

private def compatible (a b c : Entry) : Bool :=
  decide (a.1 = b.1) || decide (a.1 = c.1) || decide (b.1 = c.1) ||
    decide (a.2.2 < b.2.1) || decide (a.2.2 < c.2.1) || decide (b.2.2 < a.2.1) ||
    decide (b.2.2 < c.2.1) || decide (c.2.2 < a.2.1) || decide (c.2.2 < b.2.1)

private def Valid (i : Input) (f : Task i → Entry) : Prop :=
  i.2.1 = 2 ∧ 0 < i.2.2.2 ∧
  (∀ t, fits i.2.2.2 (taskLength i t) (f t) = true) ∧
  StrictMono (fun t => (f t).1) ∧
  (∀ a b c, compatible (f a) (f b) (f c) = true) ∧
  (∀ p ∈ i.2.2.1, ∃ a b : Task i, p = (a.val, b.val) ∧ (f a).2.2 < (f b).2.1) ∧
  ∀ p ∈ i.2.2.1, ∀ q ∈ i.2.2.1, p.2 = q.1 → (p.1, q.2) ∈ i.2.2.1

private theorem sound {i : Input} {f : Task i → Entry} (h : Valid i f) :
    WellFormed i ∧ PrecedenceConstrainedSchedulingFeasible i := by
  obtain ⟨hm, hD, hr, htags, hc, he, ht⟩ := h
  simp only [fits, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hr
  have hend (t : Task i) : (f t).2.1 + taskLength i t ≤ (f t).2.2 + 1 := by
    have := hr t
    omega
  have hprec (a b : Task i) (hab : Prec i a b) : (f a).2.2 < (f b).2.1 := by
    obtain ⟨a', b', hp, hh⟩ := he _ hab
    obtain ⟨rfl, rfl⟩ : a = a' ∧ b = b' :=
      ⟨Fin.ext (congrArg Prod.fst hp), Fin.ext (congrArg Prod.snd hp)⟩
    exact hh
  refine ⟨⟨?_, hm, ?_, { irrefl := ?_, trans := ?_ }, hD⟩, fun t => (f t).2.1, ?_, ?_, ?_⟩
  · intro l hl
    obtain ⟨t, rfl⟩ := List.mem_iff_get.mp hl
    exact (hr t).2.imp And.left And.left
  · intro p hp
    obtain ⟨a, b, rfl, -⟩ := he p hp
    exact ⟨a.isLt, b.isLt⟩
  · intro a ha
    have := hprec a a ha
    have := hr a
    omega
  · exact fun _ _ _ hab hbc => ht _ hab _ hbc rfl
  · intro u
    rw [hm]
    by_contra! hover
    obtain ⟨a, b, c, ha, hb, hc', hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp hover
    simp only [running, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb hc'
    have h₃ := hc a b c
    simp only [compatible, Bool.or_eq_true, decide_eq_true_eq] at h₃
    have h₁ := htags.injective.ne hab
    have h₂ := htags.injective.ne hac
    have h₄ := htags.injective.ne hbc
    have := hend a
    have := hend b
    have := hend c
    omega
  · intro t
    exact (hend t).trans (hr t).1.2
  · exact fun a b hab => (hend a).trans (hprec a b hab)

private def record (i : Input) (σ : Task i → ℕ) (t : Task i) : Entry :=
  (t.val + 1, σ t, σ t + taskLength i t - 1)

private theorem complete {i : Input} (hw : WellFormed i) {σ : Task i → ℕ}
    (hm : ∀ u, (running i σ u).card ≤ i.2.1) (hd : ∀ t, σ t + taskLength i t ≤ i.2.2.2)
    (hp : ∀ a b, Prec i a b → σ a + taskLength i a ≤ σ b) : Valid i (record i σ) := by
  obtain ⟨hl, htwo, he, ho, hD⟩ := hw
  have len (t : Task i) : taskLength i t = 1 ∨ taskLength i t = 2 := hl _ (List.get_mem _ _)
  refine ⟨htwo, hD, ?_, fun _ _ h => Nat.succ_lt_succ h, ?_, ?_, ?_⟩
  · intro t
    simp only [fits, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    simp only [record]
    have := hd t
    have := len t
    omega
  · intro a b c
    by_contra hbad
    simp only [compatible, Bool.or_eq_true, decide_eq_true_eq] at hbad
    simp only [record, not_or, not_lt, Nat.succ.injEq] at hbad
    let u := max (σ a) (max (σ b) (σ c))
    have hover : 2 < (running i σ u).card := by
      have hpos (t : Task i) : 0 < taskLength i t := by have := len t; omega
      have ha := hpos a
      have hb := hpos b
      have hc := hpos c
      refine Finset.two_lt_card_iff.mpr ⟨a, b, c, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals
        simp only [running, Finset.mem_filter, Finset.mem_univ, true_and, u, ne_eq, max_lt_iff,
          ← Fin.val_inj]
        omega
    exact (not_lt_of_ge (hm u)) (htwo.symm ▸ hover)
  · intro p h
    let a : Task i := ⟨p.1, (he p h).1⟩
    let b : Task i := ⟨p.2, (he p h).2⟩
    refine ⟨a, b, rfl, ?_⟩
    have := hp a b h
    have := len a
    simp only [record]
    omega
  · rintro ⟨a, b⟩ hab ⟨b', c⟩ hbc (rfl : b = b')
    exact ho.trans ⟨a, (he _ hab).1⟩ ⟨b, (he _ hab).2⟩ ⟨c, (he _ hbc).2⟩ hab hbc

/-! ### Checks on bit strings -/

private def entry (p : Bits) : Entry :=
  (decodeNat (firstFrame p), decodeNat (firstFrame (afterFrame p)),
    decodeNat (afterFrame (afterFrame p)))

private def pair (p : Bits) : ℕ × ℕ := (decodeNat (firstFrame p), decodeNat (afterFrame p))

private def dummy : Entry := (0, 0, 0)

-- Zero tags mark padding at the ends of two copies offset by one row.
private def step (a b : Entry) : Bool := decide (b.1 = 0) || decide (a.1 < b.1)

private def ordered (w : Bits) : Bool :=
  all2 (fun _ a b => step (entry a) (entry b)) [] (delimit (bitEncode dummy) ++ w)
    (w ++ bitEncode [dummy])

private def third (ab c : Bits) : Bool :=
  compatible (entry (firstFrame ab)) (entry (afterFrame ab)) (entry c)

private def second (aw b : Bits) : Bool :=
  allF third (delimit (firstFrame aw) ++ b) (afterFrame aw)

private def capacity (w : Bits) : Bool :=
  allF (fun v a => allF second (delimit a ++ v) v) w w

private def edge (w p : Bits) : Bool :=
  frameLt (firstFrame p) w && frameLt (afterFrame p) w &&
    decide ((entry (frameAt (firstFrame p) w)).2.2 < (entry (frameAt (afterFrame p) w)).2.1)

private def closes (pq r : Bits) : Bool :=
  decide ((pair (firstFrame pq)).1 = (pair r).1) && decide ((pair (afterFrame pq)).2 = (pair r).2)

private def follow (ps q : Bits) : Bool :=
  !decide ((pair (firstFrame ps)).2 = (pair q).1) ||
    anyF closes (delimit (firstFrame ps) ++ q) (afterFrame ps)

private def transitive (s : Bits) : Bool :=
  allF (fun v p => allF follow (delimit p ++ v) v) s s

private def rows (D lengths w : Bits) : Bool :=
  all2 (fun d l e => fits (decodeNat d) (decodeNat l) (entry e)) D lengths w

private def check (x w : Bits) : Bool :=
  let s := firstFrame (afterFrame (afterFrame x))
  let D := afterFrame (afterFrame (afterFrame x))
  decide (decodeNat (firstFrame (afterFrame x)) = 2) && decide (0 < decodeNat D) &&
    rows D (firstFrame x) w && ordered w && capacity w && allF edge w s && transitive s

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := Input) q.1).isSome && (bitDecode (α := List Entry) q.2).isSome &&
    check q.1 q.2

/-! ### Interpreting the frame checks -/

private theorem entry_eq {p : Bits} {e : Entry} (h : bitDecode p = some e) : entry p = e := by
  obtain ⟨ha, hbc⟩ := decode_pair_fields h
  obtain ⟨hb, hc⟩ := decode_pair_fields hbc
  exact Prod.ext (Option.some.inj ha) (Prod.ext (Option.some.inj hb) (Option.some.inj hc))

private theorem pair_eq {p : Bits} {e : ℕ × ℕ} (h : bitDecode p = some e) : pair p = e := by
  obtain ⟨ha, hb⟩ := decode_pair_fields h
  exact Prod.ext (Option.some.inj ha) (Option.some.inj hb)

private theorem rows_eq {l w : Bits} {ls : List ℕ} {es : List Entry} (D : Bits)
    (hl : bitDecode l = some ls) (hw : bitDecode w = some es) :
    rows D l w = (decide (ls.length = es.length) &&
      (ls.zip es).all fun z => fits (decodeNat D) z.1 z.2) := by
  exact all2_decode hl hw fun _ _ _ _ ha hb => by rw [Option.some.inj ha, entry_eq hb]

private theorem rows_iff {i : Input} {f : Task i → Entry} {l w D : Bits}
    (hl : bitDecode l = some i.1) (hw : bitDecode w = some (List.ofFn f))
    (hd : decodeNat D = i.2.2.2) :
    rows D l w = true ↔ ∀ t, fits i.2.2.2 (taskLength i t) (f t) = true := by
  rw [rows_eq D hl hw, hd]
  simp only [List.length_ofFn, decide_true, Bool.true_and, List.all_eq_true]
  constructor
  · intro h t
    have ht : t.val < (i.1.zip (List.ofFn f)).length := by simp [t.isLt]
    have hz := h _ (List.getElem_mem ht)
    rw [List.getElem_zip, List.getElem_ofFn] at hz
    exact hz
  · intro h z hz
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
    rw [List.getElem_zip, List.getElem_ofFn]
    exact h ⟨j, by simpa using hj⟩

private theorem pad {w : Bits} {es : List Entry} (hw : bitDecode w = some es) :
    bitDecode (w ++ bitEncode [dummy]) = some (es ++ [dummy]) := by
  change (undelimitBlocks w).bind (List.mapM bitDecode) = some es at hw
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hw
  rw [blocks_decode_sound hb]
  have hh := List.mapM_eq_some_iff_forall₂.mp hm
  clear hb hw hm
  induction hh with
  | nil => exact bitDecode_bitEncode _
  | cons hp _ ih =>
    simp only [List.map_cons, List.flatten_cons, List.append_assoc, decode_list_delimit, hp,
      ih, Option.bind_some, Option.map_some, List.cons_append]

private theorem shifted (a : Entry) (es : List Entry) (h : ∀ e ∈ es, 0 < e.1) :
    (((a :: es).zip (es ++ [dummy])).all fun p => step p.1 p.2) = true ↔
      (a :: es).Pairwise (fun x y => x.1 < y.1) := by
  induction es generalizing a with
  | nil => simp [step, dummy]
  | cons b es ih =>
    have hb := h b (by simp)
    have hi := ih b (fun e he => h e (by simp [he]))
    simp only [List.cons_append, List.zip_cons_cons, List.all_cons, Bool.and_eq_true, hi]
    rw [step, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq, or_iff_right hb.ne']
    conv_rhs => rw [List.pairwise_cons, List.forall_mem_cons]
    exact ⟨fun ⟨hab, hs⟩ => ⟨⟨hab, fun e he => hab.trans ((List.pairwise_cons.mp hs).1 e he)⟩,
      hs⟩, fun h => ⟨h.1.1, h.2⟩⟩

private theorem ordered_iff {i : Input} {f : Task i → Entry} {w : Bits}
    (hw : bitDecode w = some (List.ofFn f))
    (hr : ∀ t, fits i.2.2.2 (taskLength i t) (f t) = true) :
    ordered w = true ↔ StrictMono (fun t => (f t).1) := by
  have pos : ∀ e ∈ List.ofFn f, 0 < e.1 := by
    rw [List.forall_mem_ofFn_iff]
    intro t
    have h := hr t
    simp only [fits, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1
  have hpad : bitDecode (delimit (bitEncode dummy) ++ w) = some (dummy :: List.ofFn f) := by
    rw [decode_list_delimit, bitDecode_bitEncode, hw]; rfl
  rw [ordered, all2_decode (Q := step) hpad (pad hw) (fun _ _ _ _ ha hb => by
    rw [entry_eq ha, entry_eq hb]), Bool.and_eq_true, decide_eq_true_eq, shifted _ _ pos,
    List.pairwise_cons, List.pairwise_ofFn]
  exact ⟨fun h => h.2.2, fun h => ⟨by simp, pos, h⟩⟩

private theorem capacity_iff {i : Input} {f : Task i → Entry} {w : Bits}
    (hw : bitDecode w = some (List.ofFn f)) :
    capacity w = true ↔ ∀ a b c, compatible (f a) (f b) (f c) = true := by
  let es := List.ofFn f
  have eq : capacity w = es.all fun a => es.all fun b => es.all fun c => compatible a b c := by
    unfold capacity
    apply allF_decode hw
    intro a x ha
    apply allF_decode hw
    intro b y hb
    simp only [second, firstFrame_delimit, afterFrame_delimit]
    apply allF_decode hw
    intro c z hc
    simp only [third, firstFrame_delimit, afterFrame_delimit, entry_eq ha, entry_eq hb, entry_eq hc]
  rw [eq]
  simp only [es, List.all_eq_true, List.forall_mem_ofFn_iff]

private theorem edges_iff {i : Input} {f : Task i → Entry} {w s : Bits}
    (hw : bitDecode w = some (List.ofFn f)) (hs : bitDecode s = some i.2.2.1) :
    allF edge w s = true ↔ ∀ p ∈ i.2.2.1,
      ∃ a b : Task i, p = (a.val, b.val) ∧ (f a).2.2 < (f b).2.1 := by
  classical
  let ok := fun p : ℕ × ℕ => ∃ a b : Task i, p = (a.val, b.val) ∧ (f a).2.2 < (f b).2.1
  have atTask (j : Bits) (t : Task i) (hj : decodeNat j = t.val) :
      entry (frameAt j w) = f t := by
    have ht : decodeNat j < (List.ofFn f).length := by rw [List.length_ofFn, hj]; exact t.isLt
    rw [entry_eq (frameAt_decode hw ht), List.getElem_ofFn]
    exact congrArg f (Fin.ext hj)
  suffices h : allF edge w s = i.2.2.1.all (fun p => decide (ok p)) by
    rw [h]; simp only [List.all_eq_true, decide_eq_true_eq, ok]
  apply allF_decode hs
  intro p e he
  rw [Bool.eq_iff_iff, decide_eq_true_eq, edge, Bool.and_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, frameLt_decode hw, frameLt_decode hw, decide_eq_true_eq, decide_eq_true_eq,
    List.length_ofFn]
  have hp := pair_eq he
  constructor
  · rintro ⟨⟨ha, hb⟩, h⟩
    refine ⟨⟨_, ha⟩, ⟨_, hb⟩, hp.symm, ?_⟩
    rwa [atTask _ ⟨_, ha⟩ rfl, atTask _ ⟨_, hb⟩ rfl] at h
  · rintro ⟨a, b, rfl, h⟩
    have ha : decodeNat (firstFrame p) = a.val := congrArg Prod.fst hp
    have hb : decodeNat (afterFrame p) = b.val := congrArg Prod.snd hp
    rw [atTask _ a ha, atTask _ b hb, ha, hb]
    exact ⟨⟨a.isLt, b.isLt⟩, h⟩

private theorem transitive_iff {s : Bits} {ps : List (ℕ × ℕ)} (hs : bitDecode s = some ps) :
    transitive s = true ↔ ∀ p ∈ ps, ∀ q ∈ ps, p.2 = q.1 → (p.1, q.2) ∈ ps := by
  have he : transitive s = ps.all fun p => ps.all fun q =>
      !decide (p.2 = q.1) || ps.any fun r => decide (p.1 = r.1) && decide (q.2 = r.2) := by
    unfold transitive
    apply allF_decode hs
    intro p a ha
    apply allF_decode hs
    intro q b hb
    simp only [follow, firstFrame_delimit, afterFrame_delimit, pair_eq ha, pair_eq hb]
    congr 1
    apply anyF_decode hs
    intro r c hc
    simp only [closes, firstFrame_delimit, afterFrame_delimit, pair_eq ha, pair_eq hb, pair_eq hc]
  rw [he]
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, ← Prod.mk.injEq, Prod.mk.eta]
  constructor
  · intro h p hp q hq heq
    obtain ⟨r, hr, hr'⟩ := (h p hp q hq).resolve_left (not_not.mpr heq)
    exact hr' ▸ hr
  · intro h p hp q hq
    exact or_iff_not_imp_left.mpr fun heq => ⟨_, h p hp q hq (not_not.mp heq), rfl⟩

private theorem check_iff {x w : Bits} {i : Input} {f : Task i → Entry}
    (hx : bitDecode x = some i) (hw : bitDecode w = some (List.ofFn f)) :
    check x w = true ↔ Valid i f := by
  obtain ⟨hl, hx'⟩ := decode_pair_fields hx
  obtain ⟨hm, hx''⟩ := decode_pair_fields hx'
  obtain ⟨hs, hd⟩ := decode_pair_fields hx''
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, Option.some.inj hm, Option.some.inj hd,
    rows_iff (i := i) hl hw (Option.some.inj hd), capacity_iff (i := i) hw,
    edges_iff (i := i) hw hs, transitive_iff hs, and_assoc, Valid]
  exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun hr =>
    and_congr_left' (ordered_iff (i := i) hw hr)

/-! ### Polynomial time on the actual encoding -/

private theorem polyCapacity {w : Bits → Bits} (hw : IsPolyTime w) :
    IsPolyTime fun s => capacity (w s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have a := F.comp F
  have b := F.comp A
  have c := A
  have htag := combine Bool.or (combine Bool.or (polyNatEq (a.comp F) (b.comp F))
    (polyNatEq (a.comp F) (c.comp F))) (polyNatEq (b.comp F) (c.comp F))
  have earlier {p q : Bits → Bits} (hp : IsPolyTime p) (hq : IsPolyTime q) :
      IsPolyTime fun s => decide ((entry (p s)).2.2 < (entry (q s)).2.1) :=
    polyNatLt ((hp.comp A).comp A) ((hq.comp A).comp F)
  have h₃ : IsPolyTime fun s => third (firstFrame s) (afterFrame s) :=
    combine Bool.or (combine Bool.or (combine Bool.or (combine Bool.or
      (combine Bool.or (combine Bool.or htag (earlier a b)) (earlier a c)) (earlier b a))
      (earlier b c)) (earlier c a)) (earlier c b)
  have h₂ : IsPolyTime fun s => second (firstFrame s) (afterFrame s) :=
    polyAllF h₃ (polyPack (F.comp F) A) (F.comp A)
  exact polyAllF (P := fun v p => allF second (delimit p ++ v) v)
    (polyAllF h₂ (polyPack A F) F) hw hw

private theorem polyEdges {s w : Bits → Bits} (hs : IsPolyTime s) (hw : IsPolyTime w) :
    IsPolyTime fun x => allF edge (w x) (s x) && transitive (s x) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have he : IsPolyTime fun x => edge (firstFrame x) (afterFrame x) :=
    combine Bool.and (combine Bool.and (polyFrameLt (A.comp F) F) (polyFrameLt (A.comp A) F))
      (polyNatLt (((polyFrameAt (A.comp F) F).comp A).comp A)
        (((polyFrameAt (A.comp A) F).comp A).comp F))
  have hc : IsPolyTime fun x => closes (firstFrame x) (afterFrame x) :=
    combine Bool.and (polyNatEq ((F.comp F).comp F) (A.comp F))
      (polyNatEq ((F.comp A).comp A) (A.comp A))
  have hf : IsPolyTime fun x => follow (firstFrame x) (afterFrame x) :=
    combine Bool.or (polyNotB (polyNatEq ((F.comp F).comp A) (A.comp F)))
      (polyAnyF hc (polyPack (F.comp F) A) (F.comp A))
  exact combine Bool.and (polyAllF he hw hs) (polyAllF
    (P := fun v p => allF follow (delimit p ++ v) v) (polyAllF hf (polyPack A F) F) hs hs)

private theorem polyCheck {x w : Bits → Bits} (hx : IsPolyTime x) (hw : IsPolyTime w) :
    IsPolyTime fun s => check (x s) (w s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have zero := polyConst []
  have two := polyConst [false, true]
  have l := A.comp F
  have e := A.comp A
  have start := (e.comp A).comp F
  have last := (e.comp A).comp A
  have hrow : IsPolyTime fun s => fits (decodeNat (firstFrame s))
      (decodeNat (firstFrame (afterFrame s))) (entry (afterFrame (afterFrame s))) :=
    combine Bool.and (combine Bool.and (polyNatLt zero (e.comp F)) (polyNatLt last F))
      (combine Bool.or (combine Bool.and (polyNatEq l (polyConst [true])) (polyNatEq start last))
        (combine Bool.and (polyNatEq l two) (polyNatLt start last)))
  have hstep : IsPolyTime fun s => step (entry (firstFrame (afterFrame s)))
      (entry (afterFrame (afterFrame s))) :=
    combine Bool.or (polyNatEq (e.comp F) zero) (polyNatLt (l.comp F) (e.comp F))
  have horder : IsPolyTime fun s => ordered (w s) :=
    polyAll2 (P := fun _ a b => step (entry a) (entry b)) hstep zero
      (polyPack (polyConst (bitEncode dummy)) hw) (StreamScan.polyAppend hw (polyConst _))
  have tail := (hx.comp A).comp A
  have hD := tail.comp A
  have hr := polyAll2 (P := fun d n r => fits (decodeNat d) (decodeNat n) (entry r))
    hrow hD (hx.comp F) hw
  simp only [check, Bool.and_assoc]
  exact combine Bool.and (polyNatEq ((hx.comp A).comp F) two) (combine Bool.and
    (polyNatLt zero hD) (combine Bool.and hr (combine Bool.and horder
      (combine Bool.and (polyCapacity hw) (polyEdges (tail.comp F) hw)))))

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have n := polyDecodable_nat
  have np := polyDecodable_prod n n
  have inst : PolyDecodable Input := polyDecodable_prod (polyDecodable_list n)
    (polyDecodable_prod n (polyDecodable_prod (polyDecodable_list np) n))
  have cert := polyDecodable_list (polyDecodable_prod n np)
  apply polyFromRaw (combine Bool.and (combine Bool.and (inst _ hx) (cert _ hw)) (polyCheck hx hw))
  rintro ⟨x, w⟩
  have enc : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [Function.comp_apply, enc, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

/-! ### A quadratic witness bound -/

private theorem record_bound {x : Bits} {i : Input} (hx : bitDecode x = some i)
    {σ : Task i → ℕ} (hd : ∀ t, σ t + taskLength i t ≤ i.2.2.2) :
    (bitEncode (List.ofFn (record i σ))).length ≤ 15 * (x.length + 1) ^ 2 := by
  have hn : i.1.length ≤ x.length := decoded_fst_list_length_le hx
  have hD : i.2.2.2.size ≤ x.length + 1 := by
    have h := (decode_pair_fields (decode_pair_fields (decode_pair_fields hx).2).2).2
    rw [← Option.some.inj h, ← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    exact (Cslib.Complexity.FramedCNF.length_normalizeNat_le _).trans (Nat.add_le_add_right
      ((length_afterFrame_le _).trans ((length_afterFrame_le _).trans (length_afterFrame_le x))) _)
  let es := List.ofFn (record i σ)
  let lengths := ((es.map bitEncode).map delimit).map List.length
  have bound : ∀ y ∈ lengths, y ≤ 15 * (x.length + 1) := by
    simp only [lengths, es, List.forall_mem_map, List.forall_mem_ofFn_iff]
    intro t
    have htag : (t.val + 1).size ≤ t.val + 1 := Nat.size_le.mpr Nat.lt_two_pow_self
    have ht := hd t
    have hs := (Nat.size_le_size (show σ t ≤ i.2.2.2 by omega)).trans hD
    have he := (Nat.size_le_size (show σ t + taskLength i t - 1 ≤ i.2.2.2 by omega)).trans hD
    change (delimit (delimit (bitEncode (t.val + 1)) ++
      bitEncode (σ t, σ t + taskLength i t - 1))).length ≤ _
    rw [length_delimit, List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
      BinaryNatEncoding.bitEncode_pair_nat_length]
    simp only
    omega
  change ((es.map bitEncode).map delimit).flatten.length ≤ _
  rw [List.length_flatten]
  refine (lengths.sum_le_length_nsmul _ bound).trans ?_
  simp only [lengths, es, List.length_map, List.length_ofFn, smul_eq_mul]
  calc
    _ ≤ (x.length + 1) * (15 * (x.length + 1)) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

/-- **TWO-PROCESSOR PRECEDENCE CONSTRAINED SCHEDULING (task lengths 1 and 2) belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem twoProcessorPrecedenceSchedulingLengthsOneTwo_mem_NP :
    twoProcessorPrecedenceSchedulingLengthsOneTwoDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 15 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := Input) x with
  | none => simp [twoProcessorPrecedenceSchedulingLengthsOneTwoDec, hx, verify]
  | some i =>
    simp only [twoProcessorPrecedenceSchedulingLengthsOneTwoDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, σ, hm, hd, hp⟩
      refine ⟨bitEncode (List.ofFn (record i σ)), ?_, ?_⟩
      · simpa using record_bound hx hd
      · simp only [verify, hx, bitDecode_bitEncode, Option.isSome_some, Bool.true_and]
        exact (check_iff hx (bitDecode_bitEncode _)).mpr (complete hw hm hd hp)
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := List Entry) w with
      | none => simp [verify, hw] at hv
      | some es =>
        simp only [verify, hw, hx, Option.isSome_some, Bool.true_and] at hv
        have hlen : i.1.length = es.length := by
          have h := hv
          simp only [check, Bool.and_eq_true, rows_eq _ (decode_pair_fields hx).1 hw,
            decide_eq_true_eq] at h
          exact h.1.1.1.1.2.1
        let f : Task i → Entry := fun t => es.get (Fin.cast hlen t)
        have he : es = List.ofFn f := (List.ofFn_get es).symm.trans (List.ofFn_congr hlen.symm _)
        rw [he] at hw
        exact sound ((check_iff (f := f) hx hw).mp hv)

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorPrecedenceSchedulingLengthsOneTwo

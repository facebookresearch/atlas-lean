/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ResourceConstrainedSchedulingPrecedenceZeroOrBoundDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Resource constrained scheduling with precedence and zero-or-full demands belongs to NP

The certificate gives the row count `n` and a list of (task, slot) pairs. We check coverage
by asking for the predecessor of every positive task number in the list and of `n` itself.
There is no uniqueness check: any choice of one entry per task works, since we check all
pairs and triples. Two distinct tasks sharing a slot must include a zero demand, and no
third distinct task can share it. This avoids iterating up to the binary deadline.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ResourceConstrainedSchedulingPrecedenceZeroOrBound

open ResourceConstrainedScheduling (Task req bound running)
open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

private abbrev Inst := PrecedenceResourceSchedulingInstance
private abbrev Table := List (ℕ × ℕ)
private abbrev Cert := ℕ × Table

private def Shape (i : Inst) : Prop :=
  i.1.1 = 2 ∧ i.1.2.1 = 1 ∧ i.1.2.2.1.length = 1 ∧ 0 < bound i.1 0 ∧
  0 < i.1.2.2.2.2 ∧ ∀ row ∈ i.1.2.2.2.1, row.length = 1 ∧
    (row.getD 0 0 = 0 ∨ row.getD 0 0 = bound i.1 0)

private def Edges (n : ℕ) (es : Table) : Prop :=
  ∀ p ∈ es, p.1 < n ∧ p.2 < n ∧ ∀ q ∈ es, p.2 = q.1 → (p.1, q.2) ∈ es

private def Covered (C : Table) (k : ℕ) : Prop := k = 0 ∨ ∃ p ∈ C, p.1 + 1 = k

private def Compatible (i : Inst) (C : Table) (p q : ℕ × ℕ) : Prop :=
  ((p.1, q.1) ∈ i.2 → p.2 < q.2) ∧
  (p.2 = q.2 → p.1 ≠ q.1 →
    ((i.1.2.2.2.1.getD p.1 []).getD 0 0 = 0 ∨ (i.1.2.2.2.1.getD q.1 []).getD 0 0 = 0) ∧
    ∀ r ∈ C, r.2 = p.2 → r.1 = p.1 ∨ r.1 = q.1)

private def Valid (i : Inst) (c : Cert) : Prop :=
  i.1.2.2.2.1.length = c.1 ∧ Shape i ∧ Edges c.1 i.2 ∧ Covered c.2 c.1 ∧
  ∀ p ∈ c.2, p.1 < c.1 ∧ p.2 < i.1.2.2.2.2 ∧ Covered c.2 p.1 ∧
    ∀ q ∈ c.2, Compatible i c.2 p q

private theorem coverage {C : Table} (h : ∀ p ∈ C, Covered C p.1) {n : ℕ} (hn : Covered C n) :
    ∀ t < n, ∃ u, (t, u) ∈ C := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨⟨j, u⟩, hp, hj⟩ := hn.resolve_left (Nat.succ_ne_zero _)
    change j + 1 = n + 1 at hj
    have := Nat.add_right_cancel hj
    subst j
    intro t ht
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | rfl
    · exact ih (h _ hp) t hlt
    · exact ⟨u, hp⟩

private theorem shape_iff (i : Inst) : Shape i ↔
    ResourceConstrainedScheduling.WellFormed i.1 ∧ i.1.1 = 2 ∧ i.1.2.1 = 1 ∧
    ∀ t : Task i.1, req i.1 t 0 = 0 ∨ req i.1 t 0 = bound i.1 0 := by
  obtain ⟨⟨m, r, B, rows, D⟩, es⟩ := i
  simp only [Shape, ResourceConstrainedScheduling.WellFormed, bound, req,
    ResourceConstrainedScheduling.Task]
  constructor
  · rintro ⟨rfl, rfl, hb, hpos, hd, hr⟩
    refine ⟨⟨by decide, by decide, hb, ?_, ?_, hd⟩, rfl, rfl, ?_⟩
    · intro b h
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem h
      have : k = 0 := by omega
      subst k
      rwa [List.getD_eq_getElem _ _ hk] at hpos
    · intro row h
      refine ⟨(hr row h).1, fun k hk => ?_⟩
      have : k = 0 := by omega
      subst k
      rcases (hr row h).2 with h0 | he <;> omega
    · intro t
      rw [List.getD_eq_getElem _ _ t.isLt]
      exact (hr _ (List.getElem_mem t.isLt)).2
  · rintro ⟨⟨-, -, hb, hpos, hr, hd⟩, rfl, rfl, ht⟩
    refine ⟨rfl, rfl, hb, ?_, hd, fun row h => ⟨(hr row h).1, ?_⟩⟩
    · have h : 0 < B.length := by omega
      rw [List.getD_eq_getElem _ _ h]
      exact hpos _ (List.getElem_mem h)
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h
      simpa only [List.getD_eq_getElem _ _ hj] using ht ⟨j, hj⟩

private theorem mem_slot {i : Inst} {σ : Task i.1 → ℕ} {t : Task i.1} {u : ℕ} :
    t ∈ running i.1 σ u ↔ σ t = u := by
  simp only [running, Finset.mem_filter, Finset.mem_univ, true_and]
  omega

private theorem sound {i : Inst} {c : Cert} (h : Valid i c) :
    WellFormed i ∧ PrecedenceFeasible i := by
  obtain ⟨n, C⟩ := c
  obtain ⟨hn, hs, he, hc, hp⟩ := h
  change i.1.2.2.2.1.length = n at hn
  subst n
  obtain ⟨hw, hm, hr, hreq⟩ := (shape_iff i).mp hs
  have hall : ∀ t : Task i.1, ∃ u, (t.val, u) ∈ C := fun t =>
    coverage (C := C) (fun p h => (hp p h).2.2.1) hc t t.isLt
  choose σ hσ using hall
  have pair (a b : Task i.1) := (hp _ (hσ a)).2.2.2 _ (hσ b)
  have prec (a b : Task i.1) (hab : Prec i a b) : σ a < σ b := (pair a b).1 hab
  have ord : IsStrictOrder (Task i.1) (Prec i) := {
    irrefl := fun a h => (Nat.lt_irrefl _) (prec a a h)
    trans := fun a b d hab hbd => (he (a.val, b.val) hab).2.2 (b.val, d.val) hbd rfl }
  refine ⟨⟨⟨hw, fun p h => ⟨(he p h).1, (he p h).2.1⟩, ord⟩, hm, hr, hreq⟩,
    σ, fun t => (hp _ (hσ t)).2.1, fun u => ?_, prec, fun u k hk => ?_⟩
  · rw [hm]
    by_contra! hcard
    obtain ⟨a, b, d, ha, hb, hd, hab, had, hbd⟩ := Finset.two_lt_card_iff.mp hcard
    rw [mem_slot (i := i)] at ha hb hd
    have ht := (pair a b).2 (ha.trans hb.symm) (mt Fin.ext hab)
    rcases ht.2 _ (hσ d) (hd.trans ha.symm) with hda | hdb
    · exact had (Fin.ext hda.symm)
    · exact hbd (Fin.ext hdb.symm)
  · have : k = 0 := by omega
    subst k
    by_cases hx : ∃ a ∈ running i.1 σ u, req i.1 a 0 ≠ 0
    · obtain ⟨a, ha, hne⟩ := hx
      rw [Finset.sum_eq_single_of_mem a ha]
      · exact ((hreq a).resolve_left hne).le
      · intro b hb hba
        rw [mem_slot (i := i)] at ha hb
        exact ((pair a b).2 (ha.trans hb.symm) (mt Fin.ext (Ne.symm hba))).1.resolve_left hne
    · push Not at hx
      rw [Finset.sum_eq_zero hx]
      exact Nat.zero_le _

private def entries (i : Inst) (σ : Task i.1 → ℕ) : Table :=
  List.ofFn fun t : Task i.1 => (t.val, σ t)

private theorem complete {i : Inst} (hw : WellFormed i) {σ : Task i.1 → ℕ}
    (hd : ∀ t, σ t + 1 ≤ i.1.2.2.2.2) (hm : ∀ u, (running i.1 σ u).card ≤ i.1.1)
    (hp : ∀ t t', Prec i t t' → σ t + 1 ≤ σ t')
    (hb : ∀ u, ∀ k < i.1.2.1, ∑ t ∈ running i.1 σ u, req i.1 t k ≤ bound i.1 k) :
    Valid i (i.1.2.2.2.1.length, entries i σ) := by
  obtain ⟨⟨hwf, hed, hord⟩, htwo, hone, hr⟩ := hw
  have cov (k : ℕ) (hk : k ≤ i.1.2.2.2.1.length) : Covered (entries i σ) k := by
    cases k with
    | zero => exact .inl rfl
    | succ k =>
      let t : Task i.1 := ⟨k, hk⟩
      exact .inr ⟨(k, σ t), List.mem_ofFn.mpr ⟨t, rfl⟩, rfl⟩
  refine ⟨rfl, (shape_iff i).mpr ⟨hwf, htwo, hone, hr⟩, ?_, cov _ le_rfl, ?_⟩
  · intro p h
    refine ⟨(hed p h).1, (hed p h).2, fun q hq hmid => ?_⟩
    let a : Task i.1 := ⟨p.1, (hed p h).1⟩
    let b : Task i.1 := ⟨p.2, (hed p h).2⟩
    let d : Task i.1 := ⟨q.2, (hed q hq).2⟩
    have hbd : Prec i b d := by change (p.2, q.2) ∈ i.2; rwa [hmid, Prod.mk.eta]
    exact hord.trans a b d h hbd
  · intro p h
    obtain ⟨a, rfl⟩ := List.mem_ofFn.mp h
    refine ⟨a.isLt, hd a, cov _ a.isLt.le, fun q hq => ?_⟩
    obtain ⟨b, rfl⟩ := List.mem_ofFn.mp hq
    refine ⟨hp a b, fun heq hne => ?_⟩
    have hab : a ≠ b := fun h => hne (congrArg Fin.val h)
    have ha : a ∈ running i.1 σ (σ a) := (mem_slot (i := i)).mpr rfl
    have hb' : b ∈ running i.1 σ (σ a) := (mem_slot (i := i)).mpr heq.symm
    constructor
    · have hsub : ({a, b} : Finset _) ⊆ running i.1 σ (σ a) :=
        Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb'⟩
      have hsum := (Finset.sum_le_sum_of_subset hsub).trans (hb (σ a) 0 (by omega))
      rw [Finset.sum_pair hab] at hsum
      change req i.1 a 0 = 0 ∨ req i.1 b 0 = 0
      have := hr a
      have := hr b
      omega
    · intro r hrr he
      obtain ⟨d, rfl⟩ := List.mem_ofFn.mp hrr
      have hd' : d ∈ running i.1 σ (σ a) := (mem_slot (i := i)).mpr he
      by_contra! hbad
      have hlt := Finset.two_lt_card_iff.mpr ⟨a, b, d, ha, hb', hd', hab,
        fun e => hbad.1 (congrArg Fin.val e.symm), fun e => hbad.2 (congrArg Fin.val e.symm)⟩
      have := hm (σ a)
      omega

/-! ### Frame checks and their meaning -/

private abbrev Bits := List Bool

private theorem every {α : Type} [BitstringEncoding α] {x c : Bits} {as : List α}
    (hx : bitDecode x = some as) {P : Bits → Bits → Bool} {Q : α → Prop}
    (h : ∀ b a, bitDecode b = some a → (P c b = true ↔ Q a)) :
    allF P c x = true ↔ ∀ a ∈ as, Q a := by
  classical
  rw [allF_decode (Q := fun a => decide (Q a)) hx (fun b a hb => by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, h b a hb])]
  simp only [List.all_eq_true, decide_eq_true_eq]

private theorem somePair {x c : Bits} {as : Table} (hx : bitDecode x = some as)
    {P : Bits → Bits → Bool} {Q : ℕ × ℕ → Prop}
    (h : ∀ b a, bitDecode b = some a → (P c b = true ↔ Q a)) :
    anyF P c x = true ↔ ∃ a ∈ as, Q a := by
  classical
  rw [anyF_decode (Q := fun a => decide (Q a)) hx (fun b a hb => by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, h b a hb])]
  simp only [List.any_eq_true, decide_eq_true_eq]

private theorem fields {p : Bits} {a : ℕ × ℕ} (h : bitDecode p = some a) :
    decodeNat (firstFrame p) = a.1 ∧ decodeNat (afterFrame p) = a.2 :=
  ⟨Option.some.inj (decode_pair_fields h).1, Option.some.inj (decode_pair_fields h).2⟩

private theorem lookup {α : Type} [BitstringEncoding α] {x : Bits} {xs : List α}
    (h : bitDecode x = some xs) {d : α} (hd : bitDecode [] = some d) (j : Bits) :
    bitDecode (frameAt j x) = some (xs.getD (decodeNat j) d) := by
  by_cases hj : decodeNat j < xs.length
  · rw [List.getD_eq_getElem _ _ hj]
    exact frameAt_decode h hj
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hj)]
    change (undelimitBlocks x).bind (List.mapM bitDecode) = some xs at h
    obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
    have hl := (List.mapM_eq_some_iff_forall₂.mp hm).length_eq
    simp only [frameAt, hb, List.getD_eq_default _ _ (show bs.length ≤ decodeNat j by omega)]
    exact hd

private def firstVal (b : Bits) : Bits := frameAt [] b

private theorem value {b : Bits} {xs : List ℕ} (h : bitDecode b = some xs) :
    decodeNat (firstVal b) = xs.getD 0 0 :=
  Option.some.inj (lookup h (d := 0) rfl [])

private def impliesB (a b : Bool) : Bool := !a || b

private theorem impliesB_iff (a b : Bool) : impliesB a b = true ↔ (a = true → b = true) := by
  cases a <;> simp [impliesB]

private def shapeRaw (m r B rows D : Bits) : Bool :=
  decide (decodeNat m = decodeNat (encodeNat 2)) &&
  (decide (decodeNat r = decodeNat (encodeNat 1)) &&
  (frameCountEq (encodeNat 1) B && (decide (decodeNat [] < decodeNat (firstVal B)) &&
  (decide (decodeNat [] < decodeNat D) && allF (fun v row =>
    frameCountEq (encodeNat 1) row && (decide (decodeNat (firstVal row) = decodeNat []) ||
      decide (decodeNat (firstVal row) = decodeNat v))) (firstVal B) rows))))

private theorem shapeRaw_iff {m r B rows D : Bits} {i : Inst}
    (hm : decodeNat m = i.1.1) (hr : decodeNat r = i.1.2.1)
    (hb : bitDecode B = some i.1.2.2.1) (hw : bitDecode rows = some i.1.2.2.2.1)
    (hd : decodeNat D = i.1.2.2.2.2) : shapeRaw m r B rows D = true ↔ Shape i := by
  simp only [shapeRaw, Shape, bound, Bool.and_eq_true, decide_eq_true_eq, hm, hr, hd,
    frameCountEq_decode hb, value hb, decode_encodeNat, show decodeNat [] = 0 from rfl]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => every hw ?_
  intro b a ha
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, frameCountEq_decode ha,
    decode_encodeNat, value ha, value hb]

private def contains (es a b : Bits) : Bool :=
  anyF (fun c e => decide (decodeNat (firstFrame c) = decodeNat (firstFrame e)) &&
    decide (decodeNat (afterFrame c) = decodeNat (afterFrame e))) (delimit a ++ b) es

private theorem contains_iff {es : Bits} {E : Table} (h : bitDecode es = some E) (a b : Bits) :
    contains es a b = true ↔ (decodeNat a, decodeNat b) ∈ E := by
  unfold contains
  rw [somePair (Q := fun e => (decodeNat a, decodeNat b) = e) h (fun p e hp => by
    simp only [firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true, decide_eq_true_eq,
      (fields hp).1, (fields hp).2, Prod.ext_iff])]
  simp

private def edgesRaw (n es : Bits) : Bool :=
  allF (fun c p => decide (decodeNat (firstFrame p) < decodeNat (firstFrame c)) &&
    (decide (decodeNat (afterFrame p) < decodeNat (firstFrame c)) &&
    allF (fun d q => impliesB
      (decide (decodeNat (afterFrame (firstFrame d)) = decodeNat (firstFrame q)))
      (contains (afterFrame d) (firstFrame (firstFrame d)) (afterFrame q)))
      (delimit p ++ afterFrame c) (afterFrame c))) (delimit n ++ es) es

private theorem edgesRaw_iff {es : Bits} {E : Table} (h : bitDecode es = some E) (n : Bits) :
    edgesRaw n es = true ↔ Edges (decodeNat n) E := by
  refine every h fun p a ha => ?_
  simp only [firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true, decide_eq_true_eq,
    (fields ha).1, (fields ha).2]
  refine and_congr_right fun _ => and_congr_right fun _ => every h fun q b hb => ?_
  simp only [impliesB_iff, firstFrame_delimit, afterFrame_delimit, decide_eq_true_eq,
    contains_iff h, (fields ha).1, (fields ha).2, (fields hb).1, (fields hb).2]

private def coveredRaw (C k : Bits) : Bool :=
  decide (decodeNat k = decodeNat []) || anyF (fun j p =>
    decide (decodeNat (firstFrame p) + 1 = decodeNat j)) k C

private theorem coveredRaw_iff {C : Bits} {L : Table} (h : bitDecode C = some L) (k : Bits) :
    coveredRaw C k = true ↔ Covered L (decodeNat k) := by
  rw [coveredRaw, Bool.or_eq_true, decide_eq_true_eq]
  refine or_congr Iff.rfl (somePair h fun p a ha => ?_)
  rw [decide_eq_true_eq, (fields ha).1]

private def thirdRaw (c r : Bits) : Bool :=
  impliesB (decide (decodeNat (afterFrame r) = decodeNat (afterFrame (firstFrame c))))
    (decide (decodeNat (firstFrame r) = decodeNat (firstFrame (firstFrame c))) ||
    decide (decodeNat (firstFrame r) = decodeNat (afterFrame c)))

private def pairRaw (rows es C p q : Bits) : Bool :=
  impliesB (contains es (firstFrame p) (firstFrame q))
    (decide (decodeNat (afterFrame p) < decodeNat (afterFrame q))) &&
  impliesB (decide (decodeNat (afterFrame p) = decodeNat (afterFrame q)))
    (impliesB (!decide (decodeNat (firstFrame p) = decodeNat (firstFrame q)))
      ((decide (decodeNat (firstVal (frameAt (firstFrame p) rows)) = decodeNat []) ||
        decide (decodeNat (firstVal (frameAt (firstFrame q) rows)) = decodeNat [])) &&
      allF thirdRaw (delimit p ++ firstFrame q) C))

private theorem pairRaw_iff {i : Inst} {rows es C p q : Bits} {L : Table} {a b : ℕ × ℕ}
    (hr : bitDecode rows = some i.1.2.2.2.1) (he : bitDecode es = some i.2)
    (hc : bitDecode C = some L) (ha : bitDecode p = some a) (hb : bitDecode q = some b) :
    pairRaw rows es C p q = true ↔ Compatible i L a b := by
  simp only [pairRaw, Compatible, Bool.and_eq_true, impliesB_iff, contains_iff he,
    Bool.not_eq_true', decide_eq_false_iff_not, Bool.or_eq_true, decide_eq_true_eq,
    value (lookup hr (d := []) rfl (firstFrame p)), value (lookup hr (d := []) rfl (firstFrame q)),
    (fields ha).1, (fields ha).2, (fields hb).1, (fields hb).2, show decodeNat [] = 0 from rfl]
  refine and_congr_right fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    and_congr_right fun _ => every hc fun r d hd => ?_
  simp only [thirdRaw, impliesB_iff, firstFrame_delimit, afterFrame_delimit, Bool.or_eq_true,
    decide_eq_true_eq, (fields ha).1, (fields ha).2, (fields hb).1, (fields hd).1, (fields hd).2]

private def entryRaw (c p : Bits) : Bool :=
  let d := afterFrame c
  let e := afterFrame d
  let f := afterFrame e
  let C := afterFrame f
  decide (decodeNat (firstFrame p) < decodeNat (firstFrame c)) &&
    (decide (decodeNat (afterFrame p) < decodeNat (firstFrame d)) &&
    (coveredRaw C (firstFrame p) && allF (fun z q =>
      pairRaw (firstFrame (afterFrame z)) (firstFrame (afterFrame (afterFrame z)))
        (afterFrame (afterFrame (afterFrame z))) (firstFrame z) q) (delimit p ++ e) C))

private def checkRaw (x w : Bits) : Bool :=
  let y := firstFrame x
  let z := afterFrame (afterFrame y)
  let rows := firstFrame (afterFrame z)
  let D := afterFrame (afterFrame z)
  let es := afterFrame x
  let n := firstFrame w
  let C := afterFrame w
  frameCountEq n rows &&
    (shapeRaw (firstFrame y) (firstFrame (afterFrame y)) (firstFrame z) rows D &&
    (edgesRaw n es && (coveredRaw C n && allF entryRaw (delimit n ++ (delimit D ++
      (delimit rows ++ (delimit es ++ C)))) C)))

private theorem checkRaw_iff {x w : Bits} {i : Inst} {c : Cert} (hx : bitDecode x = some i)
    (hw : bitDecode w = some c) : checkRaw x w = true ↔ Valid i c := by
  obtain ⟨hy, he⟩ := decode_pair_fields hx
  obtain ⟨hm, ht⟩ := decode_pair_fields hy
  obtain ⟨hr, hz⟩ := decode_pair_fields ht
  obtain ⟨hb, hs⟩ := decode_pair_fields hz
  obtain ⟨hrows, hd⟩ := decode_pair_fields hs
  obtain ⟨hn, hc⟩ := decode_pair_fields hw
  have hn' : decodeNat (firstFrame w) = c.1 := Option.some.inj hn
  have hd' : decodeNat (afterFrame (afterFrame (afterFrame (afterFrame (firstFrame x))))) =
      i.1.2.2.2.2 := Option.some.inj hd
  simp only [checkRaw, Valid, Bool.and_eq_true, frameCountEq_decode hrows, decide_eq_true_eq,
    shapeRaw_iff (i := i) (Option.some.inj hm) (Option.some.inj hr) hb hrows hd',
    edgesRaw_iff he, coveredRaw_iff hc, hn']
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => every hc fun p a ha => ?_
  simp only [entryRaw, firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true,
    decide_eq_true_eq, coveredRaw_iff hc, hn', hd', (fields ha).1, (fields ha).2]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    every hc fun q b hq => ?_
  simp only [firstFrame_delimit, afterFrame_delimit, pairRaw_iff (i := i) hrows he hc ha hq]

/-! ### Polynomial time on the original bitstrings -/

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := Inst) q.1).isSome && (bitDecode (α := Cert) q.2).isSome && checkRaw q.1 q.2

private theorem polyImplies {a b : Bits → Bool} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => impliesB (a s) (b s) := combine Bool.or (polyNotB ha) hb

private theorem polyShape {m r B rows D : Bits → Bits} (hm : IsPolyTime m) (hr : IsPolyTime r)
    (hb : IsPolyTime B) (hw : IsPolyTime rows) (hd : IsPolyTime D) :
    IsPolyTime fun s => shapeRaw (m s) (r s) (B s) (rows s) (D s) := by
  have zero := polyConst []
  have one := polyConst (encodeNat 1)
  have v := polyFrameAt zero hb
  have a := polyFrameAt zero polyAfterFrame
  unfold shapeRaw
  exact combine Bool.and (polyNatEq hm (polyConst (encodeNat 2)))
    (combine Bool.and (polyNatEq hr one) (combine Bool.and (polyFrameCountEq one hb)
      (combine Bool.and (polyNatLt zero v) (combine Bool.and (polyNatLt zero hd)
        (polyAllF (combine Bool.and (polyFrameCountEq one polyAfterFrame)
          (combine Bool.or (polyNatEq a zero) (polyNatEq a polyFirstFrame))) v hw)))))

private theorem polyContains {es a b : Bits → Bits} (he : IsPolyTime es)
    (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => contains (es s) (a s) (b s) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  unfold contains
  exact polyAnyF (combine Bool.and (polyNatEq (f.comp f) (g.comp f))
    (polyNatEq (f.comp g) (g.comp g))) (polyPack ha hb) he

private theorem polyEdges {n es : Bits → Bits} (hn : IsPolyTime n) (he : IsPolyTime es) :
    IsPolyTime fun s => edgesRaw (n s) (es s) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have p := f.comp f
  unfold edgesRaw
  refine polyAllF ?_ (polyPack hn he) he
  refine combine Bool.and (polyNatLt (g.comp f) p) (combine Bool.and (polyNatLt (g.comp g) p) ?_)
  refine polyAllF ?_ (polyPack g (f.comp g)) (f.comp g)
  exact polyImplies (polyNatEq (p.comp g) (g.comp f))
    (polyContains (f.comp g) (p.comp f) (g.comp g))

-- SUBSET-SUM with both summands selected tests a binary successor without counting up to it.
private theorem polyCovered {C k : Bits → Bits} (hc : IsPolyTime C) (hk : IsPolyTime k) :
    IsPolyTime fun s => coveredRaw (C s) (k s) := by
  unfold coveredRaw
  refine combine Bool.or (polyNatEq hk (polyConst [])) (polyAnyF ?_ hk hc)
  have norm := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have input := polyPack (polyFirstFrame.comp norm)
    (polyPack ((polyAfterFrame.comp polyFirstFrame).comp norm) (polyConst (delimit (encodeNat 1))))
  have test := (StreamScan.polyPair input (polyConst [true, true])).comp
    Cslib.Complexity.Karp.isPolyTime_ssCheck
  convert test using 2 with s
  simp only [Function.comp_apply, Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  have eqn (a b : ℕ) : decide (a + 1 = b) =
      Cslib.Complexity.Karp.SSVerify.ssCheck (Cslib.Complexity.Karp.encodeSS [a, 1] b)
        [true, true] := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, Cslib.Complexity.Karp.SSVerify.ssCheck_encode]
    simp [Cslib.Complexity.Karp.SSVerify.pick]
  simpa [Cslib.Complexity.Karp.encodeSS] using
    eqn (decodeNat (firstFrame (afterFrame s))) (decodeNat (firstFrame s))

private theorem polyPairRaw {rows es C p q : Bits → Bits} (hr : IsPolyTime rows)
    (he : IsPolyTime es) (hc : IsPolyTime C) (hp : IsPolyTime p) (hq : IsPolyTime q) :
    IsPolyTime fun s => pairRaw (rows s) (es s) (C s) (p s) (q s) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have zero := polyConst []
  have a := hp.comp f
  have b := hq.comp f
  have ht : IsPolyTime fun s => thirdRaw (firstFrame s) (afterFrame s) :=
    polyImplies (polyNatEq (g.comp g) ((f.comp f).comp g))
      (combine Bool.or (polyNatEq (g.comp f) ((f.comp f).comp f))
        (polyNatEq (g.comp f) (f.comp g)))
  exact combine Bool.and (polyImplies (polyContains he a b) (polyNatLt (hp.comp g) (hq.comp g)))
    (polyImplies (polyNatEq (hp.comp g) (hq.comp g)) (polyImplies (polyNotB (polyNatEq a b))
      (combine Bool.and (combine Bool.or (polyNatEq (polyFrameAt zero (polyFrameAt a hr)) zero)
        (polyNatEq (polyFrameAt zero (polyFrameAt b hr)) zero)) (polyAllF ht (polyPack hp b) hc))))

private theorem polyEntry : IsPolyTime fun s => entryRaw (firstFrame s) (afterFrame s) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have d := f.comp g
  have e := d.comp g
  have C := (e.comp g).comp g
  unfold entryRaw
  refine combine Bool.and (polyNatLt (g.comp f) (f.comp f))
    (combine Bool.and (polyNatLt (g.comp g) (d.comp f))
      (combine Bool.and (polyCovered C (g.comp f)) (polyAllF ?_ (polyPack g e) C)))
  exact polyPairRaw (d.comp f) (e.comp f) (e.comp g) (f.comp f) g

private theorem polyCheck {x w : Bits → Bits} (hx : IsPolyTime x) (hw : IsPolyTime w) :
    IsPolyTime fun s => checkRaw (x s) (w s) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have y := hx.comp f
  have z := (y.comp g).comp g
  have rows := (z.comp g).comp f
  have D := (z.comp g).comp g
  have es := hx.comp g
  have n := hw.comp f
  have C := hw.comp g
  exact combine Bool.and (polyFrameCountEq n rows)
    (combine Bool.and (polyShape (y.comp f) ((y.comp g).comp f) (z.comp f) rows D)
      (combine Bool.and (polyEdges n es) (combine Bool.and (polyCovered C n)
        (polyAllF polyEntry (polyPack n (polyPack D (polyPack rows (polyPack es C)))) C))))

private theorem polyVerify : IsPolyTime verify := by
  have table := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have nums := polyDecodable_list polyDecodable_nat
  have base := polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod nums (polyDecodable_prod (polyDecodable_list nums) polyDecodable_nat)))
  have unframe : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have x := polyFirstFrame.comp unframe
  have w := polyAfterFrame.comp unframe
  have ok := combine Bool.and (polyDecodable_prod base table _ x)
    (polyDecodable_prod polyDecodable_nat table _ w)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw
    (combine Bool.and ok (polyCheck x w)) ?_
  rintro ⟨a, b⟩
  simp only [show bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b from rfl,
    Function.comp_apply, firstFrame_delimit, afterFrame_delimit, StreamScan.unframeBits_encode,
    verify]

/-! ### A quadratic witness -/

private theorem short {x : Bits} {i : Inst} (hx : bitDecode x = some i) {σ : Task i.1 → ℕ}
    (hd : ∀ t, σ t + 1 ≤ i.1.2.2.2.2) :
    (bitEncode (i.1.2.2.2.1.length, entries i σ)).length ≤ 9 * (x.length + 1) ^ 2 := by
  obtain ⟨hy, -⟩ := decode_pair_fields hx
  have ht := (decode_pair_fields (decode_pair_fields (decode_pair_fields hy).2).2).2
  let s := afterFrame (afterFrame (afterFrame (firstFrame x)))
  have hs : s.length ≤ x.length := by
    unfold s
    apply (length_afterFrame_le _).trans
    apply (length_afterFrame_le _).trans
    apply (length_afterFrame_le _).trans
    have := length_frames x
    omega
  have hn := (decoded_fst_list_length_le ht).trans hs
  have hD : i.1.2.2.2.2.size ≤ x.length + 1 := by
    have hv : decodeNat (afterFrame s) = i.1.2.2.2.2 := Option.some.inj (decode_pair_fields ht).2
    rw [← hv, ← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    exact (Cslib.Complexity.FramedCNF.length_normalizeNat_le _).trans
      (Nat.add_le_add_right ((length_afterFrame_le s).trans hs) 1)
  have bits : (bitEncode (entries i σ)).length ≤ x.length * (6 * (x.length + 1) + 3) := by
    rw [GraphColoring.Verification.encoded_pairs_length]
    refine (List.sum_le_length_nsmul _ (6 * (x.length + 1) + 3) ?_).trans ?_
    · intro k hk
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hk
      obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hp
      have ha : t.val.size ≤ x.length :=
        Nat.size_le.mpr ((t.isLt.trans_le hn).trans Nat.lt_two_pow_self)
      have hb := (Nat.size_le_size (Nat.le_of_succ_le (hd t))).trans hD
      dsimp only
      omega
    · rw [List.length_map, entries, List.length_ofFn, smul_eq_mul]
      exact Nat.mul_le_mul_right _ hn
  have hsize : i.1.2.2.2.1.length.size ≤ x.length :=
    Nat.size_le.mpr (hn.trans_lt Nat.lt_two_pow_self)
  change (delimit (bitEncode i.1.2.2.2.1.length) ++ bitEncode (entries i σ)).length ≤ _
  rw [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  nlinarith

/-- **RESOURCE CONSTRAINED SCHEDULING with an arbitrary partial order, `m = 2`, `r = 1` and every
requirement `0` or `B_1` belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem resourceConstrainedSchedulingPrecedenceZeroOrBound_mem_NP :
    resourceConstrainedSchedulingPrecedenceZeroOrBoundDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 9 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := Inst) x with
  | none => simp [resourceConstrainedSchedulingPrecedenceZeroOrBoundDec, verify, hx]
  | some i =>
    simp only [resourceConstrainedSchedulingPrecedenceZeroOrBoundDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, σ, hd, hm, hp, hb⟩
      let c : Cert := (i.1.2.2.2.1.length, entries i σ)
      refine ⟨bitEncode c, by simpa using short hx hd, ?_⟩
      have h := (checkRaw_iff hx (bitDecode_bitEncode c)).mpr (complete hw hd hm hp hb)
      simp [verify, hx, h]
    · rintro ⟨w, -, h⟩
      cases hw : bitDecode (α := Cert) w with
      | none => simp [verify, hw] at h
      | some c =>
        simp only [verify, Bool.and_eq_true] at h
        exact sound ((checkRaw_iff hx hw).mp h.2)

end MetaMathlibExt.Complexity.NPComplete.ResourceConstrainedSchedulingPrecedenceZeroOrBound

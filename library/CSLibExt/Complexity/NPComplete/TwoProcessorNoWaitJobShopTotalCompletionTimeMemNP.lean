/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoProcessorNoWaitJobShopTotalCompletionTimeDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.Chain
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Ring

/-!
# NP membership for two-processor no-wait job-shop total completion time

A row contains the starts of a job followed by its completion time. Thus every finish is
already in the next cell, even for a task of length zero. Another row records prefix sums of
completion times. To iterate over positions with the framed-list verifier, the certificate
also supplies a list of indices. We require it to contain zero and to be closed under each
successor needed for a lookup. It need not be sorted or free of duplicates.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorNoWaitJobShopTotalCompletionTime

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open JobShopScheduling (JobShopSchedulingInstance Task taskLength taskProcessor)

private abbrev Bits := List Bool

/-- A read need only produce a payload decoding to the requested value, not its canonical
encoding. This matters for noncanonical binary inputs. -/
private def Read {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (f : α → β) : Prop :=
  ∃ g : Bits → Bits, IsPolyTime g ∧ ∀ x a, bitDecode x = some a → bitDecode (g x) = some (f a)

private def Test {α : Type} [BitstringEncoding α] (P : α → Prop) : Prop :=
  ∃ g : Bits → Bool, IsPolyTime g ∧ ∀ x a, bitDecode x = some a → (g x = true ↔ P a)

section

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

private theorem readSelf : Read (fun a : α => a) :=
  ⟨id, ⟨Turing.idComputableInPolyTime bitEncode⟩, fun _ _ h => h⟩

private theorem readConst (n : ℕ) : Read (fun _ : α => n) :=
  ⟨_, polyConst (bitEncode n), fun _ _ _ => bitDecode_bitEncode n⟩

private theorem Read.left {f : α → β × γ} (hf : Read f) : Read (fun a => (f a).1) := by
  obtain ⟨g, hg, h⟩ := hf
  exact ⟨_, hg.comp polyFirstFrame, fun x a ha => (decode_pair_fields (h x a ha)).1⟩

private theorem Read.right {f : α → β × γ} (hf : Read f) : Read (fun a => (f a).2) := by
  obtain ⟨g, hg, h⟩ := hf
  exact ⟨_, hg.comp polyAfterFrame, fun x a ha => (decode_pair_fields (h x a ha)).2⟩

private theorem Read.up {f : α → β} (hf : Read f) : Read (fun a : α × ℕ => f a.1) := by
  obtain ⟨g, hg, h⟩ := hf
  exact ⟨_, polyFirstFrame.comp hg, fun _ _ ha => h _ _ (decode_pair_fields ha).1⟩

private theorem readNum {f : α → ℕ} (hf : Read f) :
    ∃ g : Bits → Bits, IsPolyTime g ∧ ∀ x a, bitDecode x = some a → decodeNat (g x) = f a := by
  obtain ⟨g, hg, h⟩ := hf
  exact ⟨g, hg, fun x a ha => Option.some.inj (h x a ha)⟩

private theorem Read.get {f : α → List β} {n : α → ℕ} (hf : Read f) (hn : Read n) (d : β) :
    Read (fun a => (f a).getD (n a) d) := by
  obtain ⟨g, hg, h⟩ := hf
  obtain ⟨u, hu, e⟩ := readNum hn
  refine ⟨_, polyIte (polyFrameLt hu hg) (polyFrameAt hu hg) (polyConst (bitEncode d)), ?_⟩
  intro x a ha
  dsimp only
  rw [frameLt_decode (h x a ha), ← e x a ha]
  by_cases hl : decodeNat (u x) < (f a).length
  · rw [ite_eq_left (decide_eq_true hl), List.getD_eq_getElem _ _ hl]
    exact frameAt_decode (h x a ha) hl
  · simp [hl, List.getD_eq_getElem?_getD, bitDecode_bitEncode]

private theorem Read.index {f : α → List β} {n : α → ℕ} (hf : Read f) (hn : Read n) :
    Test (fun a => n a < (f a).length) := by
  obtain ⟨g, hg, h⟩ := hf
  obtain ⟨u, hu, e⟩ := readNum hn
  refine ⟨_, polyFrameLt hu hg, fun x a ha => ?_⟩
  rw [frameLt_decode (h x a ha), e x a ha, decide_eq_true_eq]

private theorem Read.eq {f g : α → ℕ} (hf : Read f) (hg : Read g) :
    Test (fun a => f a = g a) := by
  obtain ⟨u, hu, e⟩ := readNum hf
  obtain ⟨v, hv, d⟩ := readNum hg
  exact ⟨_, polyNatEq hu hv, fun x a ha => by rw [e x a ha, d x a ha, decide_eq_true_eq]⟩

private theorem Read.lt {f g : α → ℕ} (hf : Read f) (hg : Read g) :
    Test (fun a => f a < g a) := by
  obtain ⟨u, hu, e⟩ := readNum hf
  obtain ⟨v, hv, d⟩ := readNum hg
  exact ⟨_, polyNatLt hu hv, fun x a ha => by rw [e x a ha, d x a ha, decide_eq_true_eq]⟩

-- A two-item SUBSET-SUM instance with both items selected checks an addition.
private theorem Read.add {f g k : α → ℕ} (hf : Read f) (hg : Read g) (hk : Read k) :
    Test (fun a => f a + g a = k a) := by
  obtain ⟨u, hu, e⟩ := readNum hf
  obtain ⟨v, hv, d⟩ := readNum hg
  obtain ⟨w, hw, c⟩ := readNum hk
  have norm := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have packed := polyPack (hw.comp norm) (polyPack (hu.comp norm)
    ((hv.comp norm).comp StreamScan.polyDelimit))
  refine ⟨_, (StreamScan.polyPair packed (polyConst [true, true])).comp
    Cslib.Complexity.Karp.isPolyTime_ssCheck, fun x a ha => ?_⟩
  simp only [Function.comp_apply, Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
    e x a ha, d x a ha, c x a ha]
  simpa [Cslib.Complexity.Karp.encodeSS, Cslib.Complexity.Karp.SSVerify.pick] using
    Cslib.Complexity.Karp.SSVerify.ssCheck_encode [f a, g a] (k a) [true, true]

private theorem Test.and {P Q : α → Prop} (hp : Test P) (hq : Test Q) :
    Test (fun a => P a ∧ Q a) := by
  obtain ⟨_, hf, e⟩ := hp
  obtain ⟨_, hg, d⟩ := hq
  exact ⟨_, IsPolyTime.combine Bool.and hf hg, fun x a ha => by
    rw [Bool.and_eq_true, e x a ha, d x a ha]⟩

private theorem Test.neg {P : α → Prop} (hp : Test P) : Test (fun a => ¬ P a) := by
  obtain ⟨_, hf, e⟩ := hp
  exact ⟨_, polyNotB hf, fun x a ha => by simp [← e x a ha]⟩

private theorem Test.imp {P Q : α → Prop} (hp : Test P) (hq : Test Q) :
    Test (fun a => P a → Q a) := by
  simpa only [not_and, not_not] using (hp.and hq.neg).neg

private theorem decodePack {x y : Bits} {a : α} {b : β} (hx : bitDecode x = some a)
    (hy : bitDecode y = some b) : bitDecode (delimit x ++ y) = some (a, b) := by
  change (match undelimit (delimit x ++ y) with
    | none => none
    | some (p, r) => match bitDecode (α := α) p, bitDecode (α := β) r with
      | some u, some v => some (u, v)
      | _, _ => none) = _
  simp [undelimit_delimit, hx, hy]

private theorem Test.someIndex {l : α → List ℕ} (hl : Read l) {P : α → ℕ → Prop}
    (hp : Test (fun q : α × ℕ => P q.1 q.2)) : Test (fun a => ∃ n ∈ l a, P a n) := by
  classical
  obtain ⟨g, hg, e⟩ := hl
  obtain ⟨f, hf, d⟩ := hp
  have hi : IsPolyTime (id : Bits → Bits) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  refine ⟨_, polyAnyF (P := fun x y => f (delimit x ++ y))
    ((polyPack polyFirstFrame polyAfterFrame).comp hf) hi hg, fun x a ha => ?_⟩
  rw [anyF_decode (Q := fun n => decide (P a n)) (e x a ha) (fun b n hb =>
    Bool.eq_iff_iff.mpr (by simpa using d _ (a, n) (decodePack ha hb)))]
  simp

private theorem Test.eachIndex {l : α → List ℕ} (hl : Read l) {P : α → ℕ → Prop}
    (hp : Test (fun q : α × ℕ => P q.1 q.2)) : Test (fun a => ∀ n ∈ l a, P a n) := by
  simpa using (Test.someIndex hl (P := fun a n => ¬ P a n) hp.neg).neg

private theorem Read.le {f g : α → ℕ} (hf : Read f) (hg : Read g) :
    Test (fun a => f a ≤ g a) := by simpa only [not_lt] using (hg.lt hf).neg

end

/-- Iterate over a list's positions, supplying the successor as a binary payload too. -/
private def Walk {β : Type} (L : List ℕ) (xs : List β) (P : ℕ → ℕ → Prop) : Prop :=
  ∀ n ∈ L, n < xs.length → ∃ m ∈ L, n + 1 = m ∧ P n m

private theorem Walk.run {β : Type} {L : List ℕ} {xs : List β} {P : ℕ → ℕ → Prop}
    (h : Walk L xs P) (hz : 0 ∈ L) (n : ℕ) (hn : n < xs.length) : P n (n + 1) := by
  have mem : n ∈ L := by
    induction n with
    | zero => exact hz
    | succ n ih =>
      obtain ⟨m, hm, rfl, -⟩ := h n (ih (by omega)) (by omega)
      exact hm
  obtain ⟨m, _, rfl, hp⟩ := h n mem hn
  exact hp

private theorem Walk.range {β : Type} {N : ℕ} {xs : List β} {P : ℕ → ℕ → Prop}
    (hl : xs.length ≤ N) (h : ∀ n, n < xs.length → P n (n + 1)) :
    Walk (List.range (N + 1)) xs P :=
  fun n _ hn => ⟨n + 1, List.mem_range.mpr (by omega), rfl, h n hn⟩

private theorem testWalk {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {l : α → List ℕ} {xs : α → List β} {P : α → ℕ → ℕ → Prop} (hl : Read l) (hx : Read xs)
    (hp : Test (fun q : (α × ℕ) × ℕ => P q.1.1 q.1.2 q.2)) :
    Test (fun a => Walk (l a) (xs a) (P a)) := by
  have hi : Read (fun q : α × ℕ => q.2) := readSelf.right
  refine Test.eachIndex hl (P := fun a n => n < (xs a).length →
    ∃ m ∈ l a, n + 1 = m ∧ P a n m) ((hx.up.index hi).imp ?_)
  exact Test.someIndex hl.up (P := fun q m => q.2 + 1 = m ∧ P q.1 q.2 m)
    ((hi.up.add (readConst 1) readSelf.right).and hp)

private abbrev Jobs := List (List (ℕ × ℕ))
private abbrev Table := List (List ℕ)
private abbrev Cert := List ℕ × List ℕ × Table

private def row (J : Jobs) (j : ℕ) := J.getD j []
private def cell (J : Jobs) (j k : ℕ) := (row J j).getD k (0, 0)
private def time (T : Table) (j k : ℕ) := (T.getD j []).getD k 0

/-- Compare the indicated task to every task on its processor. Equal starts must identify
positions, not just equal task data. -/
private def machine (L : List ℕ) (J : Jobs) (T : Table) (j k s : ℕ) : Prop :=
  Walk L J fun b _ => Walk L (row J b) fun d _ =>
    (cell J j k).2 = (cell J b d).2 →
      (time T j k = time T b d → j = b ∧ k = d) ∧
      (time T j k < time T b d → time T j s ≤ time T b d)

private def checkJob (L S : List ℕ) (J : Jobs) (T : Table) (K j r : ℕ) : Prop :=
  0 < (row J j).length ∧ S.getD r 0 ≤ K ∧
  Walk L (row J j) fun k s =>
    1 ≤ (cell J j k).2 ∧ (cell J j k).2 ≤ 2 ∧
    time T j k + (cell J j k).1 = time T j s ∧
    (s < (row J j).length → (cell J j k).2 ≠ (cell J j s).2) ∧
    (¬ s < (row J j).length → S.getD j 0 + time T j s = S.getD r 0) ∧
    machine L J T j k s

private def check (i : JobShopSchedulingInstance) (w : Cert) : Prop :=
  i.1 = 2 ∧ 0 < i.2.2 ∧ (∃ z ∈ w.1, z = 0) ∧ w.2.1.getD 0 0 = 0 ∧
    Walk w.1 i.2.1 (checkJob w.1 w.2.1 i.2.1 w.2.2 i.2.2)

section

variable {α : Type} [BitstringEncoding α] {L S : α → List ℕ} {J : α → Jobs} {T : α → Table}
  {K j k s r : α → ℕ}

private theorem readTime (ht : Read T) (hj : Read j) (hk : Read k) :
    Read (fun a => time (T a) (j a) (k a)) := ((ht.get hj []).get hk 0)

private theorem readCell (ha : Read J) (hj : Read j) (hk : Read k) :
    Read (fun a => cell (J a) (j a) (k a)) := (ha.get hj []).get hk (0, 0)

private theorem testMachine (hl : Read L) (ha : Read J) (ht : Read T) (hj : Read j)
    (hk : Read k) (hs : Read s) : Test (fun a => machine (L a) (J a) (T a) (j a) (k a) (s a)) := by
  unfold machine
  refine testWalk hl ha ?_
  have hb : Read (fun q : (α × ℕ) × ℕ => q.1.2) := readSelf.left.right
  refine testWalk hl.up.up (ha.up.up.get hb []) ?_
  have hd : Read (fun q : (((α × ℕ) × ℕ) × ℕ) × ℕ => q.1.2) := readSelf.left.right
  have hp := (readCell ha hj hk).right.up.up.up.up
  have hq := (readCell ha.up.up.up.up hb.up.up hd).right
  have hu := (readTime ht hj hk).up.up.up.up
  have hv := readTime ht.up.up.up.up hb.up.up hd
  exact (hp.eq hq).imp (((hu.eq hv).imp ((hj.up.up.up.up.eq hb.up.up).and
    (hk.up.up.up.up.eq hd))).and ((hu.lt hv).imp ((readTime ht hj hs).up.up.up.up.le hv)))

private theorem testJob (hl : Read L) (hv : Read S) (ha : Read J) (ht : Read T) (hb : Read K)
    (hj : Read j) (hr : Read r) :
    Test (fun a => checkJob (L a) (S a) (J a) (T a) (K a) (j a) (r a)) := by
  unfold checkJob
  have hw := ha.get hj []
  refine (hw.index (readConst 0)).and (((hv.get hr 0).le hb).and (testWalk hl hw ?_))
  have hk : Read (fun q : (α × ℕ) × ℕ => q.1.2) := readSelf.left.right
  have hs : Read (fun q : (α × ℕ) × ℕ => q.2) := readSelf.right
  have hc := readCell ha.up.up hj.up.up hk
  have hn := readTime ht.up.up hj.up.up hs
  have hi := hw.up.up.index hs
  exact ((readConst 1).le hc.right).and ((hc.right.le (readConst 2)).and
    (((readTime ht.up.up hj.up.up hk).add hc.left hn).and
    ((hi.imp (hc.right.eq (readCell ha.up.up hj.up.up hs).right).neg).and
    ((hi.neg.imp ((hv.get hj 0).up.up.add hn (hv.get hr 0).up.up)).and
    (testMachine hl.up.up ha.up.up ht.up.up hj.up.up hk hs)))))

private theorem testCheck : Test (fun q : JobShopSchedulingInstance × Cert => check q.1 q.2) := by
  have hi : Read (fun q : JobShopSchedulingInstance × Cert => q) := readSelf
  have ha := hi.left.right.left
  have hb := hi.left.right.right
  have hl := hi.right.left
  have hv := hi.right.right.left
  have ht := hi.right.right.right
  unfold check
  exact (hi.left.left.eq (readConst 2)).and (((readConst 0).lt hb).and
    ((Test.someIndex hl (P := fun _ n => n = 0) (readSelf.right.eq (readConst 0))).and
    (((hv.get (readConst 0) 0).eq (readConst 0)).and (testWalk hl ha
      (testJob hl.up.up hv.up.up ha.up.up ht.up.up hb.up.up readSelf.left.right readSelf.right)))))

end

/-- Reject malformed inputs and certificates before passing their raw payloads to the test. -/
private theorem verifier : ∃ v : Bits × Bits → Bool, IsPolyTime v ∧ ∀ x w,
    v (x, w) = true ↔ ∃ i c, bitDecode x = some i ∧ bitDecode w = some c ∧ check i c := by
  obtain ⟨g, hg, h⟩ := testCheck
  let v : Bits × Bits → Bool := fun q =>
    (bitDecode (α := JobShopSchedulingInstance) q.1).isSome &&
    (bitDecode (α := Cert) q.2).isSome && g (delimit q.1 ++ q.2)
  refine ⟨v, ?_, ?_⟩
  · have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
    have hx := polyFirstFrame.comp hu
    have hw := polyAfterFrame.comp hu
    have hn := polyDecodable_nat
    have hl := polyDecodable_list hn
    have hi : PolyDecodable JobShopSchedulingInstance := polyDecodable_prod hn
      (polyDecodable_prod (polyDecodable_list (polyDecodable_list (polyDecodable_prod hn hn))) hn)
    have hc : PolyDecodable Cert := polyDecodable_prod hl
      (polyDecodable_prod hl (polyDecodable_list hl))
    refine polyFromRaw (IsPolyTime.combine Bool.and (IsPolyTime.combine Bool.and (hi _ hx)
      (hc _ hw)) ((polyPack hx hw).comp hg)) ?_
    rintro ⟨x, w⟩
    have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
    simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
      StreamScan.unframeBits_encode, v]
  · intro x w
    cases hx : bitDecode (α := JobShopSchedulingInstance) x with
    | none => simp [v, hx]
    | some i =>
      cases hw : bitDecode (α := Cert) w with
      | none => simp [v, hw]
      | some c => simpa [v, hx, hw] using h _ (i, c) (decodePack hx hw)

/-! ### Reading a schedule from a passing table -/

private theorem row_get (J : Jobs) (j : Fin J.length) : row J j.val = J.get j :=
  List.getD_eq_getElem J [] j.isLt

private theorem cell_get (J : Jobs) (j : Fin J.length) (k : Fin (J.get j).length) :
    cell J j.val k.val = (J.get j).get k := by
  rw [cell, row_get, List.getD_eq_getElem _ _ k.isLt]; rfl

private theorem sound {i : JobShopSchedulingInstance} {w : Cert} (h : check i w) :
    WellFormed i ∧ TwoProcessorNoWaitJobShopTotalCompletionTimeFeasible i := by
  obtain ⟨hm, hK, ⟨_, hz, rfl⟩, hzero, hwalk⟩ := h
  let J := i.2.1
  let S := w.2.1
  let T := w.2.2
  have job (j : Fin J.length) := hwalk.run hz j.val j.isLt
  have len (j : Fin J.length) : 0 < (J.get j).length := by
    rw [← row_get]; exact (job j).1
  have step (j : Fin J.length) (k : Fin (J.get j).length) :=
    (job j).2.2.run hz k.val (by rw [row_get]; exact k.isLt)
  have finish (j : Fin J.length) (k : Fin (J.get j).length) :
      time T j k + taskLength i ⟨j, k⟩ = time T j (k.val + 1) := by
    change time T j k + ((J.get j).get k).1 = _
    rw [← cell_get]; exact (step j k).2.2.1
  have both (j : Fin J.length) (k : Fin (J.get j).length)
      (b : Fin J.length) (d : Fin (J.get b).length) :=
    (((step j k).2.2.2.2.2.run hz b.val b.isLt).run hz d.val (by rw [row_get]; exact d.isLt))
  constructor
  · refine ⟨⟨by omega, ?_, ?_, ?_, hK⟩, hm⟩
    · intro a ha
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp ha
      exact List.ne_nil_of_length_pos (len j)
    · intro a ha t ht
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp ha
      obtain ⟨k, rfl⟩ := List.mem_iff_get.mp ht
      rw [← cell_get, hm]
      exact ⟨(step j k).1, (step j k).2.1⟩
    · intro a ha
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp ha
      apply List.isChain_iff_getElem.mpr
      intro k hk
      have hn := (step j ⟨k, Nat.lt_of_succ_lt hk⟩).2.2.2.1 (by rw [row_get]; exact hk)
      rw [cell_get, cell_get _ j ⟨k + 1, hk⟩] at hn
      exact hn
  let C : ℕ → ℕ := fun j => time T j (row J j).length
  refine ⟨fun t => time T t.1 t.2, ?_, ?_, ?_, ?_, fun j => C j, ?_, ?_⟩
  · rintro ⟨j, k⟩ ⟨b, d⟩ hp he
    have hb := both j k b d
    rw [cell_get, cell_get] at hb
    obtain ⟨hj, hk⟩ := (hb hp).1 he
    obtain rfl := Fin.ext hj
    obtain rfl := Fin.ext hk
    rfl
  · rintro ⟨b, d⟩ ⟨j, k⟩ hp he
    have hb := both j k b d
    rw [cell_get, cell_get] at hb
    exact (finish j k).le.trans ((hb hp.symm).2 he)
  · intro j k k' hk
    exact (finish j k).le.trans (by rw [← hk])
  · intro j k k' hk
    exact (show time T j k' = time T j (k.val + 1) by rw [hk]).trans (finish j k).symm
  · intro j k hk
    change time T j (row i.2.1 j).length = _
    rw [row_get, ← hk]
    exact (finish j k).symm
  · have totals (n : ℕ) (hn : n ≤ J.length) :
        ∑ j ∈ Finset.range n, C j = S.getD n 0 ∧ S.getD n 0 ≤ i.2.2 := by
      induction n with
      | zero => exact ⟨by simpa using hzero.symm, hzero.le.trans (Nat.zero_le _)⟩
      | succ n ih =>
        let j : Fin J.length := ⟨n, hn⟩
        let k : Fin (J.get j).length := ⟨(J.get j).length - 1, by have := len j; omega⟩
        have last : k.val + 1 = (row J j).length := by
          rw [row_get]; exact Nat.sub_add_cancel (len j)
        have e := (step j k).2.2.2.2.1 (by rw [last]; exact lt_irrefl _)
        rw [last] at e
        rw [Finset.sum_range_succ, (ih (by omega)).1]
        exact ⟨e, (job j).2.1⟩
    rw [Fin.sum_univ_eq_sum_range]
    exact (totals J.length le_rfl).1.le.trans (totals J.length le_rfl).2

/-! ### Constructing a short certificate -/

private def timeline {i : JobShopSchedulingInstance} (σ : Task i → ℕ)
    (C : Fin i.2.1.length → ℕ) (j : Fin i.2.1.length) (n : ℕ) :=
  if h : n < (i.2.1.get j).length then σ ⟨j, ⟨n, h⟩⟩ else C j

private def matrix {i : JobShopSchedulingInstance} (σ : Task i → ℕ)
    (C : Fin i.2.1.length → ℕ) : Table :=
  List.ofFn fun j : Fin i.2.1.length =>
    List.ofFn fun k : Fin ((i.2.1.get j).length + 1) => timeline σ C j k

private theorem matrix_time {i : JobShopSchedulingInstance} (σ : Task i → ℕ)
    (C : Fin i.2.1.length → ℕ) (j : Fin i.2.1.length) (k : ℕ)
    (hk : k ≤ (i.2.1.get j).length) : time (matrix σ C) j k = timeline σ C j k := by
  unfold time matrix
  rw [List.getD_eq_getElem (n := j.val) _ _ (by simp), List.getElem_ofFn,
    List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_ofFn]

private def accum {n : ℕ} (C : Fin n → ℕ) (r : ℕ) : ℕ :=
  ∑ j ∈ Finset.range r, if h : j < n then C ⟨j, h⟩ else 0

private def sums {n : ℕ} (C : Fin n → ℕ) : List ℕ :=
  List.ofFn fun r : Fin (n + 1) => accum C r

private theorem sums_get {n : ℕ} (C : Fin n → ℕ) (r : ℕ) (hr : r ≤ n) :
    (sums C).getD r 0 = accum C r := by
  unfold sums
  rw [List.getD_eq_getElem _ _ (by simpa using Nat.lt_succ_of_le hr), List.getElem_ofFn]

private theorem accum_le {n : ℕ} (C : Fin n → ℕ) (r : ℕ) (hr : r ≤ n) :
    accum C r ≤ ∑ j, C j := by
  rw [Finset.sum_fin_eq_sum_range]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hr)

private theorem cert_length {N : ℕ} (S : List ℕ) (T : Table)
    (hs : S.length ≤ N + 1) (hb : ∀ b ∈ S, b.size ≤ N + 1)
    (ht : T.length ≤ N + 1) (hr : ∀ r ∈ T, r.length ≤ N + 1 ∧ ∀ b ∈ r, b.size ≤ N + 1) :
    (bitEncode (List.range (N + 1), S, T)).length ≤ 21 * (N + 1) ^ 3 := by
  let a := (N + 1) * (2 * (N + 1) + 1)
  have hl : (bitEncode (List.range (N + 1))).length ≤ a :=
    bounded_nat_list_encode_length_le _ _ (by simp) (fun _ h => List.mem_range.mp h)
  have hS : (bitEncode S).length ≤ a := (list_nat_encode_length_le S _ hb).trans
    (Nat.mul_le_mul_right _ hs)
  have rows (B : Table) (h : ∀ r ∈ B, r.length ≤ N + 1 ∧ ∀ b ∈ r, b.size ≤ N + 1) :
      (bitEncode B).length ≤ B.length * (2 * a + 1) := by
    induction B with
    | nil => exact Nat.zero_le _
    | cons b B ih =>
      obtain ⟨hlen, hsize⟩ := h b (by simp)
      have h₁ : (bitEncode b).length ≤ a := (list_nat_encode_length_le b _ hsize).trans
        (Nat.mul_le_mul_right _ hlen)
      have h₂ := ih (fun r hmem => h r (by simp [hmem]))
      change (delimit (bitEncode b) ++ bitEncode B).length ≤ _
      rw [List.length_append, length_delimit, List.length_cons, Nat.succ_mul B.length]
      omega
  have hT := (rows T hr).trans (Nat.mul_le_mul_right _ ht)
  change (delimit (bitEncode (List.range (N + 1))) ++
    (delimit (bitEncode S) ++ bitEncode T)).length ≤ _
  simp only [List.length_append, length_delimit]
  calc
    _ ≤ 2 * a + 1 + (2 * a + 1 + (N + 1) * (2 * a + 1)) := by omega
    _ ≤ 21 * (N + 1) ^ 3 := by unfold a; ring_nf; omega

private theorem input_bounds {x : Bits} {i : JobShopSchedulingInstance}
    (hx : bitDecode x = some i) :
    i.2.1.length ≤ x.length ∧ (∀ j : Fin i.2.1.length, (i.2.1.get j).length ≤ x.length) ∧
      i.2.2.size ≤ x.length + 1 := by
  refine ⟨decoded_middle_list_length_le hx, ?_⟩
  obtain ⟨m, p, rfl, _, hp⟩ := decoded_pair_parts hx
  obtain ⟨jobs, K, rfl, hj, hk⟩ := decoded_pair_parts hp
  have h := sum_le_of_decode List.length (fun _ _ => decoded_list_length_le) hj
  have hK : decodeNat K = i.2.2 := Option.some.inj hk
  have hb := Cslib.Complexity.FramedCNF.length_normalizeNat_le K
  rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, hK,
    BinaryNatEncoding.length_encodeNat] at hb
  simp only [List.length_append, length_delimit]
  refine ⟨fun j => ?_, by omega⟩
  have hle : (i.2.1.get j).length ≤ (i.2.1.map List.length).sum :=
    List.le_sum_of_mem (List.mem_map.mpr ⟨_, List.get_mem _ j, rfl⟩)
  exact (hle.trans h).trans (by omega)

private theorem complete {x : Bits} {i : JobShopSchedulingInstance} (hx : bitDecode x = some i)
    (hw : WellFormed i) (hf : TwoProcessorNoWaitJobShopTotalCompletionTimeFeasible i) :
    ∃ w : Cert, (bitEncode w).length ≤ 21 * (x.length + 1) ^ 3 ∧ check i w := by
  obtain ⟨⟨_, hnonempty, hproc, hchain, hK⟩, hm⟩ := hw
  obtain ⟨σ, hinj, hsep, _, hnw, C, hlast, hsum⟩ := hf
  obtain ⟨hn, hl, hsize⟩ := input_bounds hx
  have start (j : Fin i.2.1.length) (k : Fin (i.2.1.get j).length) :
      time (matrix σ C) j k = σ ⟨j, k⟩ := by
    rw [matrix_time _ _ _ _ k.isLt.le]; simp [timeline]
  have next (j : Fin i.2.1.length) (k : Fin (i.2.1.get j).length) :
      σ ⟨j, k⟩ + taskLength i ⟨j, k⟩ = timeline σ C j (k.val + 1) := by
    unfold timeline
    split
    · next h => exact (hnw j k ⟨_, h⟩ rfl).symm
    · exact (hlast j k (by omega)).symm
  refine ⟨(List.range (x.length + 1), sums C, matrix σ C), ?_, ?_⟩
  · apply cert_length
    · simpa [sums] using hn
    · intro b hb
      obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hb
      exact (Nat.size_le_size ((accum_le C r (Nat.le_of_lt_succ r.isLt)).trans hsum)).trans hsize
    · simpa [matrix] using hn.trans (Nat.le_succ _)
    · intro R hR
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hR
      refine ⟨by simpa using hl j, ?_⟩
      intro b hb
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hb
      have leC : timeline σ C j k ≤ C j := by
        refine Nat.decreasingInduction' (motive := fun m => timeline σ C j m ≤ C j)
          ?_ (Nat.le_of_lt_succ k.isLt) ?_
        · intro m hm _ ih
          have e := next j ⟨m, hm⟩
          have he : timeline σ C j m = σ ⟨j, ⟨m, hm⟩⟩ := by
            simp only [timeline, dite_eq_left hm]
          rw [he]
          exact (Nat.le_add_right _ _).trans (e.le.trans ih)
        · simp [timeline]
      have hC : C j ≤ ∑ a, C a :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      exact (Nat.size_le_size (leC.trans (hC.trans hsum))).trans hsize
  · refine ⟨hm, hK, ⟨0, List.mem_range.mpr (by omega), rfl⟩, ?_, Walk.range hn ?_⟩
    · change (sums C).getD 0 0 = 0
      rw [sums_get _ _ (Nat.zero_le _)]
      simp [accum]
    intro a ha
    let j : Fin i.2.1.length := ⟨a, ha⟩
    change checkJob _ (sums C) i.2.1 (matrix σ C) i.2.2 j (j.val + 1)
    have hr : (row i.2.1 j).length ≤ x.length := by rw [row_get]; exact hl j
    refine ⟨?_, ?_, Walk.range hr ?_⟩
    · rw [row_get]; exact List.length_pos_iff.mpr (hnonempty _ (List.get_mem _ j))
    · rw [sums_get _ _ j.isLt]; exact (accum_le C _ j.isLt).trans hsum
    intro u hu
    rw [row_get] at hu
    let k : Fin (i.2.1.get j).length := ⟨u, hu⟩
    have hp := hproc _ (List.get_mem _ j) _ (List.get_mem _ k)
    rw [hm] at hp
    have finish := (next j k).trans (matrix_time σ C j (u + 1) hu).symm
    rw [cell_get _ j k, start j k, row_get]
    refine ⟨hp.1, hp.2, finish, ?_, ?_, ?_⟩
    · intro hs
      rw [cell_get _ j ⟨u + 1, hs⟩]
      exact List.isChain_iff_getElem.mp (hchain _ (List.get_mem _ j)) u hs
    · intro hs
      rw [sums_get _ _ j.isLt.le, sums_get _ _ j.isLt, matrix_time _ _ _ _ hu]
      unfold timeline
      split
      · contradiction
      · simp [accum, Finset.sum_range_succ, j.isLt]
    · refine Walk.range hn ?_
      intro b hb
      let p : Fin i.2.1.length := ⟨b, hb⟩
      refine Walk.range (by rw [row_get _ p]; exact hl p) ?_
      intro d hd
      rw [row_get _ p] at hd
      let q : Fin (i.2.1.get p).length := ⟨d, hd⟩
      rw [cell_get _ j k, cell_get _ p q, start j k, start p q]
      intro he
      constructor
      · intro e
        have eq := hinj ⟨j, k⟩ ⟨p, q⟩ he e
        exact ⟨congrArg (fun t : Task i => t.1.val) eq, congrArg (fun t : Task i => t.2.val) eq⟩
      · intro hlt
        exact finish.ge.trans (hsep ⟨p, q⟩ ⟨j, k⟩ he.symm hlt)

/-- **TWO-PROCESSOR NO-WAIT JOB-SHOP TOTAL COMPLETION TIME belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem twoProcessorNoWaitJobShopTotalCompletionTime_mem_NP :
    twoProcessorNoWaitJobShopTotalCompletionTimeDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨v, hv, spec⟩ := verifier
  refine ⟨Polynomial.C 21 * (Polynomial.X + 1) ^ 3, v, hv, fun x => ?_⟩
  cases hx : bitDecode (α := JobShopSchedulingInstance) x with
  | none => simp [twoProcessorNoWaitJobShopTotalCompletionTimeDec, hx, spec]
  | some i =>
    simp only [twoProcessorNoWaitJobShopTotalCompletionTimeDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, h⟩ := complete hx hw hf
      exact ⟨bitEncode c, by simpa using hc, (spec _ _).mpr ⟨i, c, hx, bitDecode_bitEncode _, h⟩⟩
    · rintro ⟨w, -, h⟩
      obtain ⟨i', c, hi, -, hc⟩ := (spec _ _).mp h
      obtain rfl := Option.some.inj (hi.symm.trans hx)
      exact sound hc

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorNoWaitJobShopTotalCompletionTime

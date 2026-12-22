/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopChainsLateJobsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import Mathlib.Data.List.Nodup

/-!
# Unit-time multiprocessor-task open shop with chains and a bound on late jobs

Rank the occupied time slots to obtain a small table of start times. Two unit operations
conflict exactly when their starts agree, and a job meets its due date exactly when every
start precedes that date. A list covering the late jobs lets the verifier compare their
number with the binary bound by counting frames. The schedule itself rules out cycles.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopChainsLateJobs

open MultiprocessorTaskOpenShopChainsTardiness (MultiprocessorTaskOpenShopChainsTardinessInstance
  dueDate)
open MultiprocessorTaskOpenShopPrecedenceMakespan (IsMPTOpenShopPrecedenceSchedule
  IsMPTOpenShopSchedule)
open MultipurposeFlowShopPrecedenceMakespan (StagesWellFormed completionTime)
open UnitFlowShopPrecedenceMakespan (Prec UnitJobs)
open F3UnitChainsLateJobs (ChainsWellFormed)
open ComplexityTheory BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### Reading the fields of an arbitrary successful decode -/

private abbrev Bits := List Bool

section

variable {A B C : Type} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding C]

-- A read may return a noncanonical encoding. In particular we never compare raw payloads.
private def Reads (f : A → B) : Prop :=
  ∃ g : Bits → Bits, IsPolyTime g ∧ ∀ s a, bitDecode s = some a → bitDecode (g s) = some (f a)

private def Tests (P : A → Prop) : Prop :=
  ∃ g : Bits → Bool, IsPolyTime g ∧ ∀ s a, bitDecode s = some a → (g s = true ↔ P a)

private theorem readsId : Reads (fun a : A => a) :=
  ⟨id, ⟨Turing.idComputableInPolyTime bitEncode⟩, fun _ _ h => h⟩

private theorem literal (n : ℕ) : Reads (fun _ : A => n) :=
  ⟨_, polyConst (bitEncode n), fun _ _ _ => bitDecode_bitEncode _⟩

private theorem Reads.fst {f : A → B × C} (h : Reads f) : Reads (fun a => (f a).1) := by
  obtain ⟨_, hg, e⟩ := h
  exact ⟨_, hg.comp polyFirstFrame, fun s a ha => (decode_pair_fields (e s a ha)).1⟩

private theorem Reads.snd {f : A → B × C} (h : Reads f) : Reads (fun a => (f a).2) := by
  obtain ⟨_, hg, e⟩ := h
  exact ⟨_, hg.comp polyAfterFrame, fun s a ha => (decode_pair_fields (e s a ha)).2⟩

private theorem Reads.up {f : A → B} (h : Reads f) : Reads (fun p : A × C => f p.1) := by
  obtain ⟨_, hg, e⟩ := h
  exact ⟨_, polyFirstFrame.comp hg, fun s a ha => e _ _ (decode_pair_fields ha).1⟩

private theorem decode_pack {s t : Bits} {a : A} {b : B} (ha : bitDecode s = some a)
    (hb : bitDecode t = some b) : bitDecode (delimit s ++ t) = some (a, b) := by
  rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit]
  simp [ha, hb]

private theorem Reads.get {f : A → List B} {j : A → ℕ} (h : Reads f) (k : Reads j) (d : B) :
    Reads (fun a => (f a).getD (j a) d) := by
  obtain ⟨g, hg, e⟩ := h
  obtain ⟨v, hv, u⟩ := k
  refine ⟨_, polyIte (polyFrameLt hv hg) (polyFrameAt hv hg) (polyConst (bitEncode d)), ?_⟩
  intro s a ha
  have hj : decodeNat (v s) = j a := Option.some.inj (u s a ha)
  simp only [frameLt_decode (e s a ha), hj, decide_eq_true_eq, List.getD_eq_getElem?_getD]
  by_cases hl : j a < (f a).length
  · have ht := frameAt_decode (e s a ha) (j := v s) (by rwa [hj])
    simpa [hj, hl] using ht
  · simp [hl]

private theorem Reads.consZero {f : A → List ℕ} (h : Reads f) :
    Reads (fun a => 0 :: f a) := by
  obtain ⟨_, hg, e⟩ := h
  refine ⟨_, polyPack (polyConst (bitEncode (0 : ℕ))) hg, fun s a ha => ?_⟩
  rw [decode_list_delimit, bitDecode_bitEncode, e s a ha]
  rfl

private theorem Tests.and {P Q : A → Prop} (h : Tests P) (k : Tests Q) :
    Tests (fun a => P a ∧ Q a) := by
  obtain ⟨_, hg, e⟩ := h
  obtain ⟨_, hv, u⟩ := k
  exact ⟨_, combine Bool.and hg hv, fun s a ha => by
    rw [Bool.and_eq_true, e s a ha, u s a ha]⟩

private theorem Tests.imp {P Q : A → Prop} (h : Tests P) (k : Tests Q) :
    Tests (fun a => P a → Q a) := by
  obtain ⟨_, hg, e⟩ := h
  obtain ⟨_, hv, u⟩ := k
  exact ⟨_, combine (fun b c => !b || c) hg hv, fun s a ha => by
    simp [← e s a ha, ← u s a ha, imp_iff_not_or]⟩

private theorem Tests.not {P : A → Prop} (h : Tests P) : Tests (fun a => ¬P a) := by
  obtain ⟨_, hg, e⟩ := h
  exact ⟨_, polyNotB hg, fun s a ha => by simp [← e s a ha]⟩

private theorem Reads.eq {f j : A → ℕ} (h : Reads f) (k : Reads j) :
    Tests (fun a => f a = j a) := by
  obtain ⟨_, hg, e⟩ := h
  obtain ⟨_, hv, u⟩ := k
  exact ⟨_, polyNatEq hg hv, fun s a ha => by
    rw [decide_eq_true_eq, Option.some.inj (e s a ha), Option.some.inj (u s a ha)]⟩

private theorem Reads.lt {f j : A → ℕ} (h : Reads f) (k : Reads j) :
    Tests (fun a => f a < j a) := by
  obtain ⟨_, hg, e⟩ := h
  obtain ⟨_, hv, u⟩ := k
  exact ⟨_, polyNatLt hg hv, fun s a ha => by
    rw [decide_eq_true_eq, Option.some.inj (e s a ha), Option.some.inj (u s a ha)]⟩

private theorem Reads.below {j : A → ℕ} {f : A → List B} (k : Reads j) (h : Reads f) :
    Tests (fun a => j a < (f a).length) := by
  obtain ⟨_, hg, e⟩ := h
  obtain ⟨_, hv, u⟩ := k
  exact ⟨_, polyFrameLt hv hg, fun s a ha => by
    rw [frameLt_decode (e s a ha), decide_eq_true_eq, Option.some.inj (u s a ha)]⟩

private theorem Reads.count {f : A → List B} {j : A → ℕ} (h : Reads f) (k : Reads j) :
    Tests (fun a => (f a).length = j a) := by
  obtain ⟨_, hg, e⟩ := h
  obtain ⟨_, hv, u⟩ := k
  exact ⟨_, polyFrameCountEq hv hg, fun s a ha => by
    rw [frameCountEq_decode (e s a ha), decide_eq_true_eq, Option.some.inj (u s a ha)]⟩

private theorem Reads.each {f : A → List B} {P : A → B → Prop} (h : Reads f)
    (k : Tests (fun p : A × B => P p.1 p.2)) : Tests (fun a => ∀ b ∈ f a, P a b) := by
  classical
  obtain ⟨_, hg, e⟩ := h
  obtain ⟨v, hv, u⟩ := k
  have hi : IsPolyTime (fun s : Bits => s) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  refine ⟨_, polyAllF (P := fun s t => v (delimit s ++ t))
    ((polyPack polyFirstFrame polyAfterFrame).comp hv) hi hg, fun s a ha => ?_⟩
  rw [allF_decode (e s a ha) (Q := fun b => decide (P a b))]
  · simp [List.all_eq_true]
  · intro t b hb
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact u _ _ (decode_pack ha hb)

private theorem Reads.some {f : A → List B} {P : A → B → Prop} (h : Reads f)
    (k : Tests (fun p : A × B => P p.1 p.2)) : Tests (fun a => ∃ b ∈ f a, P a b) := by
  simpa only [not_forall, Classical.not_not, exists_prop] using
    (h.each (P := fun a b => ¬ P a b) k.not).not

private theorem Reads.member {j : A → ℕ} {f : A → List ℕ} (k : Reads j) (h : Reads f) :
    Tests (fun a => j a ∈ f a) := by
  simpa using h.some (P := fun a b => b = j a) (readsId.snd.eq k.up)

end

/-! ### Binary indices for the bounded loops

Each auxiliary row pairs a binary index with padding. To check that the indices cover a
list, start at its length and require a predecessor for each positive index. The predecessor
is verified by counting the same padding with and without one extra frame. This does not
need a counter running up to the value of an arbitrary binary input.
-/

private abbrev Indices := List (ℕ × List ℕ)

private def Closed (r : Indices) : Prop :=
  ∀ e ∈ r, 0 < e.1 → ∃ p ∈ r, p.2.length = p.1 ∧ (0 :: p.2).length = e.1

private def Covers (r : Indices) (n : ℕ) : Prop := ∃ e ∈ r, n = e.1

private def over (r : Indices) (n : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ e ∈ r, e.1 < n → P e.1

private theorem over_iff {r : Indices} {n : ℕ} (hr : Closed r) (hn : Covers r n)
    {P : ℕ → Prop} : over r n P ↔ ∀ i : Fin n, P i := by
  refine ⟨fun h i => ?_, fun h e _ he => h ⟨_, he⟩⟩
  have aux : ∀ m, i.val ≤ m → Covers r m → Covers r i.val := by
    intro m him
    induction him with
    | refl => exact id
    | step h ih =>
      rintro ⟨e, he, eq⟩
      obtain ⟨p, hp, hl, hs⟩ := hr e he (by omega)
      exact ih ⟨p, hp, by rw [List.length_cons] at hs; omega⟩
  obtain ⟨e, he, hi⟩ := aux n i.isLt.le hn
  rw [hi]
  exact h e he (hi ▸ i.isLt)

private abbrev Inst := MultiprocessorTaskOpenShopChainsTardinessInstance
private abbrev Cert := Indices × List (List ℕ) × List ℕ
private abbrev Data := Inst × Cert

private def indexCheck (i : Inst) (r : Indices) : Prop :=
  Closed r ∧ Covers r i.2.1.length ∧ Covers r i.2.2.1.length ∧ Covers r i.2.2.2.1.length

private def uniqueKeys {B C : Type} (r : Indices) (l : List B) (d : B) (key : B → C) : Prop :=
  over r l.length fun j => over r l.length fun k => key (l.getD j d) = key (l.getD k d) → j = k

private theorem uniqueKeys_iff {B C : Type} {r : Indices} {l : List B} {d : B} {key : B → C}
    (hr : Closed r) (hl : Covers r l.length) : uniqueKeys r l d key ↔ (l.map key).Nodup := by
  simp only [uniqueKeys, over_iff hr hl, List.nodup_iff_injective_getElem, Function.Injective,
    List.getD_eq_getElem _ _ (Fin.isLt _), List.getElem_map, Fin.ext_iff]
  simp only [Fin.forall_iff, List.length_map]

private def stageCheck (i : Inst) (r : Indices) : Prop :=
  0 < i.2.1.length ∧ (∀ m ∈ i.2.1, ∀ a ∈ m, a < i.1) ∧ uniqueKeys r i.2.1 [] List.toFinset

private def jobCheck (i : Inst) (r : Indices) : Prop :=
  0 < i.2.2.1.length ∧ ∀ j ∈ i.2.2.1,
    (∃ e ∈ r, j.1.length = e.1 ∧ i.2.1.length = e.1) ∧ ∀ p ∈ j.1, p = 1

private def arcCheck (i : Inst) (r : Indices) : Prop :=
  uniqueKeys r i.2.2.2.1 (0, 0) id ∧
    (∀ a ∈ i.2.2.2.1, a.1 < i.2.2.1.length ∧ a.2 < i.2.2.1.length) ∧
    (∀ a ∈ i.2.2.2.1, ∀ b ∈ i.2.2.2.1, a.1 = b.1 → a.2 = b.2) ∧
    (∀ a ∈ i.2.2.2.1, ∀ b ∈ i.2.2.2.1, a.2 = b.2 → a.1 = b.1)

-- A short table still determines a total schedule: missing entries start at zero.
private def start (w : Cert) (j s : ℕ) := (w.2.1.getD j []).getD s 0

private def pairCheck (i : Inst) (w : Cert) (j s k t : ℕ) : Prop :=
  (start w j s = start w k t → (j = k → s = t) ∧
    ((∃ a ∈ i.2.1.getD s [], a ∈ i.2.1.getD t []) → j = k ∧ s = t)) ∧
  ((∃ a ∈ i.2.2.2.1, a.1 = j ∧ a.2 = k) → start w j s < start w k t)

private def operationCheck (i : Inst) (w : Cert) : Prop :=
  over w.1 i.2.2.1.length fun j => over w.1 i.2.1.length fun s =>
    (¬ start w j s < (i.2.2.1.getD j ([], 0)).2 → j ∈ w.2.2) ∧
    over w.1 i.2.2.1.length fun k => over w.1 i.2.1.length fun t => pairCheck i w j s k t

private def check (q : Data) : Prop :=
  indexCheck q.1 q.2.1 ∧ q.1.1 = 2 ∧ stageCheck q.1 q.2.1 ∧ jobCheck q.1 q.2.1 ∧
    arcCheck q.1 q.2.1 ∧ operationCheck q.1 q.2 ∧ ¬q.1.2.2.2.2 < q.2.2.2.length

/-! ### Polynomial running time of the checks -/

section

variable {A B : Type} [BitstringEncoding A] [BitstringEncoding B]

private theorem Reads.covers {f : A → List B} {r : A → Indices} (h : Reads r) (l : Reads f) :
    Tests (fun a => Covers (r a) (f a).length) := by
  unfold Covers
  apply h.some
  exact l.up.count readsId.snd.fst

private theorem Reads.over {f : A → List B} {r : A → Indices} {P : A → ℕ → Prop}
    (h : Reads r) (l : Reads f) (k : Tests (fun p : A × (ℕ × List ℕ) => P p.1 p.2.1)) :
    Tests (fun a => over (r a) (f a).length (P a)) := by
  unfold MultiprocessorTaskOpenShopChainsLateJobs.over
  apply h.each
  exact (readsId.snd.fst.below l.up).imp k

private theorem Reads.sameSet {f g : A → List ℕ} (h : Reads f) (k : Reads g) :
    Tests (fun a => (f a).toFinset = (g a).toFinset) := by
  have sub {u v : A → List ℕ} (hu : Reads u) (hv : Reads v) :
      Tests (fun a => (u a).toFinset ⊆ (v a).toFinset) := by
    simp only [Finset.subset_iff, List.mem_toFinset]
    apply hu.each
    exact readsId.snd.member hv.up
  simpa only [le_antisymm_iff] using (sub h k).and (sub k h)

private theorem Reads.pairEq {f g : A → ℕ × ℕ} (h : Reads f) (k : Reads g) :
    Tests (fun a => f a = g a) := by
  simp only [Prod.ext_iff]
  exact (h.fst.eq k.fst).and (h.snd.eq k.snd)

private theorem Reads.start {w : A → Cert} {j s : A → ℕ} (h : Reads w) (hj : Reads j)
    (hs : Reads s) : Reads (fun a => start (w a) (j a) (s a)) :=
  (h.snd.fst.get hj []).get hs 0

end

private theorem testsIndex : Tests (fun q : Data => indexCheck q.1 q.2.1) := by
  have i := (readsId (A := Data)).fst
  have r := (readsId (A := Data)).snd.fst
  refine Tests.and ?_ ((r.covers i.snd.fst).and ((r.covers i.snd.snd.fst).and
    (r.covers i.snd.snd.snd.fst)))
  unfold Closed
  apply r.each
  refine Tests.imp ((literal 0).lt readsId.snd.fst) ?_
  apply r.up.some
  exact (readsId.snd.snd.count readsId.snd.fst).and
    (readsId.snd.snd.consZero.count readsId.fst.snd.fst)

private theorem testsStage : Tests (fun q : Data => stageCheck q.1 q.2.1) := by
  have i := (readsId (A := Data)).fst
  have r := (readsId (A := Data)).snd.fst
  have m := i.snd.fst
  unfold stageCheck uniqueKeys
  refine ((literal 0).below m).and (Tests.and ?_ ?_)
  · apply m.each
    apply Reads.each readsId.snd
    exact readsId.snd.lt i.fst.up.up
  · apply r.over m
    apply r.up.over m.up
    exact ((m.up.up.get readsId.fst.snd.fst []).sameSet
      (m.up.up.get readsId.snd.fst [])).imp (readsId.fst.snd.fst.eq readsId.snd.fst)

private theorem testsJob : Tests (fun q : Data => jobCheck q.1 q.2.1) := by
  have i := (readsId (A := Data)).fst
  have r := (readsId (A := Data)).snd.fst
  have j := i.snd.snd.fst
  unfold jobCheck
  refine ((literal 0).below j).and ?_
  apply j.each
  apply Tests.and
  · apply r.up.some
    exact (readsId.fst.snd.fst.count readsId.snd.fst).and
      (i.snd.fst.up.up.count readsId.snd.fst)
  · apply Reads.each readsId.snd.fst
    exact readsId.snd.eq (literal 1)

private theorem testsArc : Tests (fun q : Data => arcCheck q.1 q.2.1) := by
  have i := (readsId (A := Data)).fst
  have r := (readsId (A := Data)).snd.fst
  have a := i.snd.snd.snd.fst
  have j := i.snd.snd.fst
  unfold arcCheck uniqueKeys
  refine Tests.and ?_ (Tests.and ?_ (Tests.and ?_ ?_))
  · apply r.over a
    apply r.up.over a.up
    exact ((a.up.up.get readsId.fst.snd.fst (0, 0)).pairEq
      (a.up.up.get readsId.snd.fst (0, 0))).imp (readsId.fst.snd.fst.eq readsId.snd.fst)
  · apply a.each
    exact (readsId.snd.fst.below j.up).and (readsId.snd.snd.below j.up)
  · apply a.each
    apply a.up.each
    exact (readsId.fst.snd.fst.eq readsId.snd.fst).imp (readsId.fst.snd.snd.eq readsId.snd.snd)
  · apply a.each
    apply a.up.each
    exact (readsId.fst.snd.snd.eq readsId.snd.snd).imp (readsId.fst.snd.fst.eq readsId.snd.fst)

private theorem testsPair {A : Type} [BitstringEncoding A] {i : A → Inst} {w : A → Cert}
    {j s k t : A → ℕ} (hi : Reads i) (hw : Reads w) (hj : Reads j) (hs : Reads s)
    (hk : Reads k) (ht : Reads t) :
    Tests (fun a => pairCheck (i a) (w a) (j a) (s a) (k a) (t a)) := by
  have x := hw.start hj hs
  have y := hw.start hk ht
  have m := hi.snd.fst
  unfold pairCheck
  refine ((x.eq y).imp (((hj.eq hk).imp (hs.eq ht)).and
    (Tests.imp ?_ ((hj.eq hk).and (hs.eq ht))))).and (Tests.imp ?_ (x.lt y))
  · apply (m.get hs []).some
    exact readsId.snd.member (m.get ht []).up
  · apply hi.snd.snd.snd.fst.some
    exact (readsId.snd.fst.eq hj.up).and (readsId.snd.snd.eq hk.up)

private theorem testsOperations : Tests (fun q : Data => operationCheck q.1 q.2) := by
  have i := (readsId (A := Data)).fst
  have w := (readsId (A := Data)).snd
  have j := i.snd.snd.fst
  have m := i.snd.fst
  unfold operationCheck
  apply w.fst.over j
  apply w.fst.up.over m.up
  apply Tests.and
  · exact ((w.up.up.start readsId.fst.snd.fst readsId.snd.fst).lt
      (j.up.up.get readsId.fst.snd.fst ([], 0)).snd).not.imp
        (readsId.fst.snd.fst.member w.snd.snd.up.up)
  · apply w.fst.up.up.over j.up.up
    apply w.fst.up.up.up.over m.up.up.up
    exact testsPair i.up.up.up.up w.up.up.up.up readsId.fst.fst.fst.snd.fst
      readsId.fst.fst.snd.fst readsId.fst.snd.fst readsId.snd.fst

private theorem testsCheck : Tests check := by
  have q := readsId (A := Data)
  exact testsIndex.and ((q.fst.fst.eq (literal 2)).and (testsStage.and (testsJob.and
    (testsArc.and (testsOperations.and (q.fst.snd.snd.snd.snd.below q.snd.snd.snd).not)))))

-- On the input pair, unpack the two lists of bits and check both decoders before
-- applying the predicate on their framed pair. This also rejects malformed words.
private theorem verifier : ∃ v : Bits × Bits → Bool, IsPolyTime v ∧ ∀ x w,
    v (x, w) = true ↔ ∃ i c, bitDecode x = some i ∧ bitDecode w = some c ∧ check (i, c) := by
  obtain ⟨f, hf, he⟩ := testsCheck
  have hi : PolyDecodable Inst := by
    repeat' first | apply polyDecodable_prod | apply polyDecodable_list | exact polyDecodable_nat
  have hc : PolyDecodable Cert := by
    repeat' first | apply polyDecodable_prod | apply polyDecodable_list | exact polyDecodable_nat
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := polyFirstFrame.comp hu
  have w := polyAfterFrame.comp hu
  refine ⟨fun p => (bitDecode (α := Inst) p.1).isSome && (bitDecode (α := Cert) p.2).isSome &&
    f (delimit p.1 ++ p.2), polyFromRaw (combine Bool.and (combine Bool.and (hi _ x) (hc _ w))
      ((polyPack x w).comp hf)) ?_, ?_⟩
  · rintro ⟨a, b⟩
    simp only [show bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b from rfl,
      Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode]
  · intro a b
    dsimp only
    cases ha : bitDecode (α := Inst) a with
    | none => simp
    | some i =>
      cases hb : bitDecode (α := Cert) b with
      | none => simp
      | some c => simp [he _ _ (decode_pack ha hb)]

/-! ### Correctness on decoded inputs -/

private abbrev Job (i : Inst) := Fin i.2.2.1.length
private abbrev Stage (i : Inst) := Fin i.2.1.length
private abbrev Schedule (i : Inst) := Job i → Stage i → ℕ

private def valid (i : Inst) (σ : Schedule i) :=
  IsMPTOpenShopPrecedenceSchedule i.2.1 i.2.2.2.1 σ

private def late (i : Inst) (σ : Schedule i) :=
  Finset.univ.filter fun j => dueDate i j < completionTime (fun _ _ => 1) σ j

private theorem mem_late {i : Inst} {σ : Schedule i} {j : Job i} :
    j ∈ late i σ ↔ ∃ s, ¬ σ j s < dueDate i j := by
  simp only [late, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← not_le, completionTime, Finset.sup_le_iff]
  simp only [Finset.mem_univ, forall_const, Nat.succ_le_iff, not_forall]

private theorem valid_iff {i : Inst} {σ : Schedule i} : valid i σ ↔
    ∀ j s k t, (σ j s = σ k t → (j = k → s = t) ∧
      ((∃ a ∈ i.2.1.get s, a ∈ i.2.1.get t) → j = k ∧ s = t)) ∧
      (Prec i.2.2.2.1 j k → σ j s < σ k t) := by
  simp only [valid, IsMPTOpenShopPrecedenceSchedule, IsMPTOpenShopSchedule,
    Nat.Ico_succ_singleton, Finset.disjoint_singleton, completionTime, Finset.sup_le_iff,
    Finset.mem_univ, forall_const, Nat.succ_le_iff]
  constructor
  · rintro ⟨⟨hjob, hmach⟩, hp⟩ j s k t
    refine ⟨fun he => ⟨?_, ?_⟩, fun h => hp j k h t s⟩
    · rintro rfl
      exact of_not_not fun hn => hjob j s t hn he
    · intro ha
      exact Prod.mk.inj (of_not_not fun hn => hmach j s k t hn ha he)
  · intro h
    refine ⟨⟨?_, ?_⟩, fun j k hp t s => (h j s k t).2 hp⟩
    · exact fun j s t hn he => hn (((h j s j t).1 he).1 rfl)
    · exact fun j s k t hn ha he => hn (Prod.ext (((h j s k t).1 he).2 ha).1
        (((h j s k t).1 he).2 ha).2)

private theorem operationCheck_iff {i : Inst} {w : Cert} (hr : indexCheck i w.1)
    {σ : Schedule i} (hσ : ∀ (j : Job i) (s : Stage i), start w j s = σ j s) :
    operationCheck i w ↔ valid i σ ∧ ∀ j ∈ late i σ, j.val ∈ w.2.2 := by
  have arc (j k : Job i) : (∃ a ∈ i.2.2.2.1, a.1 = j.val ∧ a.2 = k.val) ↔
      Prec i.2.2.2.1 j k := by simp [Prec, Prod.exists]
  simp only [operationCheck, over_iff hr.1 hr.2.1, over_iff hr.1 hr.2.2.1, pairCheck,
    List.getD_eq_getElem _ _ (Fin.isLt _), hσ, valid_iff, arc, mem_late, dueDate,
    List.get_eq_getElem, Fin.val_inj]
  constructor
  · intro h
    exact ⟨fun j s => (h j s).2, fun j ⟨s, hs⟩ => (h j s).1 hs⟩
  · rintro ⟨hp, hl⟩ j s
    exact ⟨fun hs => hl j ⟨s, hs⟩, hp j s⟩

-- Every chain arc strictly increases the time at the first stage. There is a first
-- stage, and the endpoints are checked before using the resulting ranking.
private theorem acyclic {i : Inst} {σ : Schedule i} (hs : 0 < i.2.1.length)
    (ha : ∀ a ∈ i.2.2.2.1, a.1 < i.2.2.1.length ∧ a.2 < i.2.2.1.length) (hv : valid i σ) :
    ∀ j, ¬ Relation.TransGen (fun j k => (j, k) ∈ i.2.2.2.1) j j := by
  let rank (j : ℕ) := if hj : j < i.2.2.1.length then σ ⟨j, hj⟩ ⟨0, hs⟩ else 0
  have step (j k : ℕ) (h : (j, k) ∈ i.2.2.2.1) : rank j < rank k := by
    obtain ⟨hj, hk⟩ := ha (j, k) h
    change j < _ at hj
    change k < _ at hk
    simp only [rank, dite_eq_left hj, dite_eq_left hk]
    exact (valid_iff.mp hv _ _ _ _).2 h
  have path {j k : ℕ} (h : Relation.TransGen (fun a b => (a, b) ∈ i.2.2.2.1) j k) :
      rank j < rank k := by
    induction h with
    | single h => exact step _ _ h
    | tail _ h ih => exact ih.trans (step _ _ h)
  exact fun j h => (lt_irrefl (rank j)) (path h)

private theorem formation_iff {i : Inst} {r : Indices} {σ : Schedule i} (hr : indexCheck i r)
    (hv : valid i σ) :
    (i.1 = 2 ∧ stageCheck i r ∧ jobCheck i r ∧ arcCheck i r) ↔ WellFormed i := by
  have unit (j : List ℕ × ℕ) : (∃ e ∈ r, j.1.length = e.1 ∧ i.2.1.length = e.1) ↔
      j.1.length = i.2.1.length := by
    obtain ⟨e, he, h⟩ := hr.2.1
    exact ⟨fun ⟨_, _, h₁, h₂⟩ => h₁.trans h₂.symm, fun h' => ⟨e, he, h'.trans h, h⟩⟩
  simp only [stageCheck, jobCheck, arcCheck, unit, uniqueKeys_iff hr.1 hr.2.1,
    uniqueKeys_iff hr.1 hr.2.2.2, List.map_id, WellFormed,
    MultiprocessorTaskOpenShopChainsTardiness.WellFormed, StagesWellFormed,
    UnitJobs, List.forall_mem_map, ChainsWellFormed, ← List.length_pos_iff]
  constructor
  · rintro ⟨h₂, ⟨hs, hm⟩, ⟨hj, hu⟩, hn, ha, hf, hg⟩
    exact ⟨⟨h₂, ⟨hs, hm⟩, hu, hn, ha, fun a h b k e => Prod.ext e (hf a h b k e),
      fun a h b k e => Prod.ext (hg a h b k e) e, acyclic hs ha hv⟩, hj⟩
  · rintro ⟨⟨h₂, hs, hu, hn, ha, hf, hg, -⟩, hj⟩
    exact ⟨h₂, hs, ⟨hj, hu⟩, hn, ha, fun a h b k e => congrArg Prod.snd (hf a h b k e),
      fun a h b k e => congrArg Prod.fst (hg a h b k e)⟩

private theorem sound {i : Inst} {w : Cert} (h : check (i, w)) :
    WellFormed i ∧ MultiprocessorTaskOpenShopChainsLateJobsFeasible i := by
  obtain ⟨hr, h₂, hs, hj, ha, ho, hk⟩ := h
  let σ : Schedule i := fun j s => start w j s
  obtain ⟨hv, hl⟩ := (operationCheck_iff (σ := σ) hr (fun _ _ => rfl)).mp ho
  refine ⟨(formation_iff hr hv).mp ⟨h₂, hs, hj, ha⟩, σ, hv, ?_⟩
  calc
    (late i σ).card ≤ w.2.2.toFinset.card := Finset.card_le_card_of_injOn Fin.val
      (fun j hj => List.mem_toFinset.mpr (hl j hj)) (fun _ _ _ _ => Fin.ext)
    _ ≤ w.2.2.length := List.toFinset_card_le _
    _ ≤ i.2.2.2.2 := le_of_not_gt hk

/-! ### Removing idle slots and writing a short certificate -/

private theorem compress {i : Inst} {σ : Schedule i} (hv : valid i σ) :
    ∃ τ : Schedule i, valid i τ ∧ late i τ ⊆ late i σ ∧
      ∀ j s, τ j s < i.2.2.1.length * i.2.1.length := by
  let times := Finset.univ.image (fun p : Job i × Stage i => σ p.1 p.2)
  let before (t : ℕ) := times.filter (· < t)
  have mem (j : Job i) (s : Stage i) : σ j s ∈ times :=
    Finset.mem_image.mpr ⟨(j, s), Finset.mem_univ _, rfl⟩
  let τ : Schedule i := fun j s => (before (σ j s)).card
  have mono {j s k t} (h : σ j s < σ k t) : τ j s < τ k t := by
    apply Finset.card_lt_card
    refine ⟨fun _ hx => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,
      lt_trans (Finset.mem_filter.mp hx).2 h⟩, fun hsub => ?_⟩
    exact lt_irrefl _ (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨mem j s, h⟩))).2
  refine ⟨τ, valid_iff.mpr ?_, ?_, ?_⟩
  · intro j s k t
    have hp := valid_iff.mp hv j s k t
    refine ⟨fun he => hp.1 ?_, fun h => mono (hp.2 h)⟩
    exact le_antisymm (not_lt.mp fun h => (mono h).ne he.symm)
      (not_lt.mp fun h => (mono h).ne he)
  · intro j hj
    obtain ⟨s, hs⟩ := mem_late.mp hj
    have hle : τ j s ≤ σ j s := by
      rw [← Finset.card_range (σ j s)]
      exact Finset.card_le_card fun _ h => Finset.mem_range.mpr (Finset.mem_filter.mp h).2
    exact mem_late.mpr ⟨s, fun h => hs (hle.trans_lt h)⟩
  · intro j s
    have hlt : before (σ j s) ⊂ times :=
      ⟨Finset.filter_subset _ _, fun h => lt_irrefl _ (Finset.mem_filter.mp (h (mem j s))).2⟩
    apply (Finset.card_lt_card hlt).trans_le
    simpa [Job, Stage] using (Finset.card_image_le (s := Finset.univ)
      (f := fun p : Job i × Stage i => σ p.1 p.2))

private def indices (n : ℕ) : Indices :=
  (List.range (n + 1)).map fun k => (k, List.replicate k 0)

private theorem indices_closed (n : ℕ) : Closed (indices n) := by
  intro e he h
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
  cases k with
  | zero => exact False.elim (Nat.lt_irrefl 0 h)
  | succ k =>
    exact ⟨(k, List.replicate k 0), List.mem_map.mpr ⟨k,
      List.mem_range.mpr (Nat.lt_of_succ_lt (List.mem_range.mp hk)), rfl⟩, by simp⟩

private theorem indices_cover {n k : ℕ} (h : k ≤ n) : Covers (indices n) k :=
  ⟨(k, List.replicate k 0), List.mem_map.mpr ⟨k, List.mem_range.mpr (Nat.lt_succ_of_le h),
    rfl⟩, rfl⟩

private theorem indices_check {x : Bits} {i : Inst} (h : bitDecode x = some i) :
    indexCheck i (indices x.length) := by
  have h₁ := (decode_pair_fields h).2
  have h₂ := (decode_pair_fields h₁).2
  have l₁ := length_afterFrame_le x
  have l₂ := length_afterFrame_le (afterFrame x)
  exact ⟨indices_closed _, indices_cover (decoded_middle_list_length_le h),
    indices_cover ((decoded_middle_list_length_le h₁).trans l₁),
    indices_cover ((decoded_middle_list_length_le h₂).trans (l₂.trans l₁))⟩

private noncomputable def certificate (n : ℕ) (i : Inst) (σ : Schedule i) : Cert :=
  (indices n, List.ofFn fun j => List.ofFn (σ j), (late i σ).toList.map Fin.val)

private theorem complete {x : Bits} {i : Inst} {σ : Schedule i} (hx : bitDecode x = some i)
    (hw : WellFormed i) (hv : valid i σ) (hk : (late i σ).card ≤ i.2.2.2.2) :
    check (i, certificate x.length i σ) := by
  have hr := indices_check hx
  obtain ⟨h₂, hs, hj, ha⟩ := (formation_iff hr hv).mpr hw
  refine ⟨hr, h₂, hs, hj, ha, ?_, by simpa [certificate] using hk⟩
  apply (operationCheck_iff (σ := σ) hr _).mpr
  · exact ⟨hv, fun j h => List.mem_map.mpr ⟨j, Finset.mem_toList.mpr h, rfl⟩⟩
  · intro j s
    simp [start, certificate, List.getD_eq_getElem?_getD, j.isLt, s.isLt]

-- A list with at most m payloads of b bits needs at most m(2b + 1) bits after framing.
private theorem framedBound {A : Type} [BitstringEncoding A] {m b : ℕ} (l : List A)
    (hl : l.length ≤ m) (he : ∀ a ∈ l, (bitEncode a).length ≤ b) :
    (bitEncode l).length ≤ m * (2 * b + 1) := by
  refine le_trans (b := l.length * (2 * b + 1)) ?_ (Nat.mul_le_mul_right _ hl)
  clear hl
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    have ha := he a List.mem_cons_self
    have ht := ih fun x hx => he x (List.mem_cons_of_mem a hx)
    change (delimit (bitEncode a) ++ bitEncode l).length ≤ _
    rw [List.length_append, length_delimit, List.length_cons, Nat.succ_mul l.length]
    omega

private theorem certificate_bound {x : Bits} {i : Inst} {σ : Schedule i}
    (hx : bitDecode x = some i) (ht : ∀ j s, σ j s < i.2.2.1.length * i.2.1.length) :
    (bitEncode (certificate x.length i σ)).length ≤ 50 * (x.length + 1) ^ 4 := by
  let m := x.length + 1
  have hpos : 1 ≤ m := Nat.succ_pos _
  have hj : i.2.2.1.length ≤ m := ((decoded_middle_list_length_le (decode_pair_fields hx).2).trans
    (length_afterFrame_le x)).trans (Nat.le_succ _)
  have hs : i.2.1.length ≤ m := (decoded_middle_list_length_le hx).trans (Nat.le_succ _)
  have hi : (bitEncode (indices x.length)).length ≤
      m * (2 * (2 * m + 1 + m * (2 * m + 1)) + 1) := by
    refine framedBound _ (by simp [indices, m]) ?_
    intro e he
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
    have hk' : k < m := List.mem_range.mp hk
    have hp := bounded_nat_list_encode_length_le (List.replicate k 0) m
      (by simpa using hk'.le) (by simp [m])
    have hl : k.size ≤ m := Nat.size_le.mpr (hk'.trans Nat.lt_two_pow_self)
    change (delimit (bitEncode k) ++ bitEncode (List.replicate k 0)).length ≤ _
    rw [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    omega
  have hrows : (bitEncode (List.ofFn fun j => List.ofFn (σ j))).length ≤
      m * (2 * (m * (2 * (m * m) + 1)) + 1) := by
    refine framedBound _ (by simpa using hj) ?_
    intro row hrow
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hrow
    refine (list_nat_encode_length_le _ (m * m) ?_).trans (Nat.mul_le_mul_right _ (by
      simpa using hs))
    intro a ha
    obtain ⟨s, rfl⟩ := List.mem_ofFn.mp ha
    exact Nat.size_le.mpr (((ht j s).trans_le (Nat.mul_le_mul hj hs)).trans Nat.lt_two_pow_self)
  have hl := bounded_nat_list_encode_length_le ((late i σ).toList.map Fin.val) m (by
    rw [List.length_map, Finset.length_toList]
    exact (late i σ).card_le_univ.trans (by simpa [Job] using hj)) (by
      intro a ha
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp ha
      exact j.isLt.trans_le hj)
  change (delimit (bitEncode (indices x.length)) ++
    (delimit (bitEncode (List.ofFn fun j => List.ofFn (σ j))) ++
      bitEncode ((late i σ).toList.map Fin.val))).length ≤ 50 * m ^ 4
  simp only [List.length_append, length_delimit]
  have h₂ := Nat.le_mul_of_pos_right m hpos
  have h₃ := Nat.le_mul_of_pos_right (m * m) hpos
  have h₄ := Nat.le_mul_of_pos_right (m * m * m) hpos
  nlinarith

/-- **`OMPT2|chains; p_ij = 1|ΣU_i` belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem multiprocessorTaskOpenShopChainsLateJobs_mem_NP :
    multiprocessorTaskOpenShopChainsLateJobsDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨v, hv, he⟩ := verifier
  refine ⟨Polynomial.C 50 * (Polynomial.X + 1) ^ 4, v, hv, fun x => ?_⟩
  constructor
  · intro h
    cases hx : bitDecode (α := Inst) x with
    | none => simp [multiprocessorTaskOpenShopChainsLateJobsDec, hx] at h
    | some i =>
      simp only [multiprocessorTaskOpenShopChainsLateJobsDec, hx, decide_eq_true_eq] at h
      obtain ⟨hw, σ, hs, hk⟩ := h
      obtain ⟨τ, ht, hl, hb⟩ := compress (i := i) (σ := σ) hs
      refine ⟨bitEncode (certificate x.length i τ), ?_, (he _ _).mpr
        ⟨i, _, hx, bitDecode_bitEncode _, complete hx hw ht ((Finset.card_le_card hl).trans hk)⟩⟩
      simpa using certificate_bound (i := i) (σ := τ) hx hb
  · rintro ⟨w, -, h⟩
    obtain ⟨i, c, hx, -, hc⟩ := (he _ _).mp h
    simpa [multiprocessorTaskOpenShopChainsLateJobsDec, hx] using sound hc

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopChainsLateJobs

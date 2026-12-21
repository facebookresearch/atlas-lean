/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoProcessorTreePrecedenceCompletionTimeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.PairProjection
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max

/-!
# NP membership for two-processor tree precedence scheduling

The certificate supplies start and finish times, prefix sums of finish times and a short
binary multiplication trace for the common weight. The capacity test looks for three
intervals with a common point, never enumerating all times up to the binary bound.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorTreePrecedenceCompletionTime

open SchedulingToMinimizeWeightedCompletionTime (taskLength running weight weightedCompletionTime)
open MetaMathlibExt BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open Cslib.Complexity.Karp Cslib.Complexity.FramedCNF

/-! ### Tests on the decoded instance and certificate

We keep track of a raw implementation of each field and test. It need only agree on
successfully decoded inputs, but must run in polynomial time on every bit string. In a
bounded quantifier the entire context travels along as the first field of a pair.
-/

private abbrev Bits := List Bool

section Tests

variable {A B D : Type} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding D]

private def Reads (f : A → B) : Prop :=
  ∃ r : Bits → Bits, IsPolyTime r ∧ ∀ x a, bitDecode x = some a → bitDecode (r x) = some (f a)

private def Test (P : A → Prop) : Prop :=
  ∃ v : Bits → Bool, IsPolyTime v ∧ ∀ x a, bitDecode x = some a → (v x = true ↔ P a)

private theorem Reads.self : Reads (fun a : A => a) :=
  ⟨fun x => x, isPolyTime_dup.comp Cslib.Complexity.isPolyTime_fst, fun _ _ h => h⟩

private theorem Reads.const (b : B) : Reads (fun _ : A => b) :=
  ⟨_, polyConst (bitEncode b), fun _ _ _ => bitDecode_bitEncode b⟩

private theorem Reads.fst {f : A → B × D} (h : Reads f) : Reads (fun a => (f a).1) := by
  obtain ⟨_, hr, hs⟩ := h
  exact ⟨_, hr.comp polyFirstFrame, fun x a hx => (decode_pair_fields (hs x a hx)).1⟩

private theorem Reads.snd {f : A → B × D} (h : Reads f) : Reads (fun a => (f a).2) := by
  obtain ⟨_, hr, hs⟩ := h
  exact ⟨_, hr.comp polyAfterFrame, fun x a hx => (decode_pair_fields (hs x a hx)).2⟩

private theorem Reads.nat {f : A → ℕ} (h : Reads f) :
    ∃ r : Bits → Bits, IsPolyTime r ∧ ∀ x a, bitDecode x = some a → decodeNat (r x) = f a := by
  obtain ⟨r, hr, hs⟩ := h
  exact ⟨r, hr, fun x a hx => Option.some.inj (hs x a hx)⟩

private theorem Reads.lookup {l : A → List B} {j : A → ℕ} (d : B) (hl : Reads l) (hj : Reads j) :
    Reads (fun a => (l a).getD (j a) d) := by
  obtain ⟨r, hr, hs⟩ := hl
  obtain ⟨u, hu, hv⟩ := hj.nat
  refine ⟨_, polyIte (polyFrameLt hu hr) (polyFrameAt hu hr) (polyConst (bitEncode d)), ?_⟩
  intro x a hx
  have he := hs x a hx
  dsimp only
  rw [frameLt_decode he, ← hv x a hx]
  by_cases h : decodeNat (u x) < (l a).length
  · rw [ite_eq_left (decide_eq_true h), List.getD_eq_getElem _ _ h]
    exact frameAt_decode he h
  · rw [ite_eq_right (by simpa using h), List.getD_eq_default _ _ (not_lt.mp h)]
    exact bitDecode_bitEncode d

variable {P Q : A → Prop} {f g : A → ℕ}

private theorem Test.and (hp : Test P) (hq : Test Q) : Test (fun a => P a ∧ Q a) := by
  obtain ⟨_, hv, hs⟩ := hp
  obtain ⟨_, hw, ht⟩ := hq
  exact ⟨_, IsPolyTime.combine Bool.and hv hw, fun x a hx => by
    rw [Bool.and_eq_true, hs x a hx, ht x a hx]⟩

private theorem Test.or (hp : Test P) (hq : Test Q) : Test (fun a => P a ∨ Q a) := by
  obtain ⟨_, hv, hs⟩ := hp
  obtain ⟨_, hw, ht⟩ := hq
  exact ⟨_, IsPolyTime.combine Bool.or hv hw, fun x a hx => by
    rw [Bool.or_eq_true, hs x a hx, ht x a hx]⟩

private theorem Test.not (hp : Test P) : Test (fun a => ¬ P a) := by
  obtain ⟨_, hv, hs⟩ := hp
  exact ⟨_, polyNotB hv, fun x a hx => by simp [← hs x a hx]⟩

private theorem Test.imp (hp : Test P) (hq : Test Q) : Test (fun a => P a → Q a) := by
  simpa only [imp_iff_not_or] using hp.not.or hq

private theorem Test.eq (hf : Reads f) (hg : Reads g) : Test (fun a => f a = g a) := by
  obtain ⟨_, hr, hs⟩ := hf.nat
  obtain ⟨_, hu, hv⟩ := hg.nat
  exact ⟨_, polyNatEq hr hu, fun x a hx => by simp [hs x a hx, hv x a hx]⟩

private theorem Test.lt (hf : Reads f) (hg : Reads g) : Test (fun a => f a < g a) := by
  obtain ⟨_, hr, hs⟩ := hf.nat
  obtain ⟨_, hu, hv⟩ := hg.nat
  exact ⟨_, polyNatLt hr hu, fun x a hx => by simp [hs x a hx, hv x a hx]⟩

private theorem Test.le (hf : Reads f) (hg : Reads g) : Test (fun a => f a ≤ g a) := by
  simpa only [not_lt] using (Test.lt hg hf).not

private theorem Test.count {l : A → List B} (hl : Reads l) (hf : Reads f) :
    Test (fun a => (l a).length = f a) := by
  obtain ⟨_, hr, hs⟩ := hl
  obtain ⟨_, hu, hv⟩ := hf.nat
  exact ⟨_, polyFrameCountEq hu hr, fun x a hx => by
    rw [frameCountEq_decode (hs x a hx), hv x a hx, decide_eq_true_eq]⟩

private theorem decodeContext {x y : Bits} {a : A} {b : B}
    (ha : bitDecode x = some a) (hb : bitDecode y = some b) :
    bitDecode (delimit x ++ y) = some (a, b) := by
  change (match undelimit (delimit x ++ y) with
    | none => none
    | some (u, v) => match bitDecode (α := A) u, bitDecode (α := B) v with
      | some c, some d => some (c, d)
      | _, _ => none) = _
  rw [(Cslib.CookLevin.undelimit_eq_some_iff _ x y).mpr rfl]
  simp [ha, hb]

private theorem Test.all {l : A → List B} {R : A → B → Prop} (hl : Reads l)
    (hp : Test (fun z : A × B => R z.1 z.2)) : Test (fun a => ∀ b ∈ l a, R a b) := by
  classical
  obtain ⟨r, hr, hs⟩ := hl
  obtain ⟨v, hv, ht⟩ := hp
  refine ⟨_, polyAllF (P := fun x y => v (delimit x ++ y))
    ((polyPack polyFirstFrame polyAfterFrame).comp hv)
    (isPolyTime_dup.comp Cslib.Complexity.isPolyTime_fst) hr, ?_⟩
  intro x a hx
  rw [allF_decode (Q := fun b => decide (R a b)) (hs x a hx) (by
    intro y b hy
    exact Bool.eq_iff_iff.mpr (by simp [ht _ _ (decodeContext hx hy)]))]
  simp

private theorem Test.ex {l : A → List B} {R : A → B → Prop} (hl : Reads l)
    (hp : Test (fun z : A × B => R z.1 z.2)) : Test (fun a => ∃ b ∈ l a, R a b) := by
  classical
  simpa using (Test.all (R := fun a b => ¬ R a b) hl hp.not).not

-- Balance a three-term ledger entry, including the carry term of a multiplication step.
private theorem Reads.digits (hf : Reads f) :
    ∃ r : Bits → Bits, IsPolyTime r ∧ ∀ x a, bitDecode x = some a → r x = encodeNat (f a) := by
  obtain ⟨r, hr, hs⟩ := hf.nat
  exact ⟨_, hr.comp NormalizeMachine.isPolyTime_normalizeNat, fun x a hx => by
    simp only [Function.comp_apply, normalizeNat_eq_encode_decode, hs x a hx]⟩

private theorem Test.balance {h t : A → ℕ} (hf : Reads f) (hg : Reads g) (hh : Reads h)
    (ht : Reads t) : Test (fun a => f a + g a + h a = t a) := by
  obtain ⟨_, hu, su⟩ := hf.digits
  obtain ⟨_, hv, sv⟩ := hg.digits
  obtain ⟨_, hw, sw⟩ := hh.digits
  obtain ⟨_, hz, sz⟩ := ht.digits
  have input := polyPack hz (polyPack hu (polyPack hv (polyPack hw (polyConst []))))
  refine ⟨_, (polyPair input (polyConst [true, true, true])).comp isPolyTime_ssCheck, ?_⟩
  intro x a hx
  simp only [Function.comp_apply, su x a hx, sv x a hx, sw x a hx, sz x a hx]
  change SSVerify.ssCheck (encodeSS [f a, g a, h a] (t a)) _ = true ↔ _
  rw [SSVerify.ssCheck_encode]
  simp [SSVerify.pick, add_assoc]

end Tests

private abbrev Inst := TwoProcessorTreePrecedenceCompletionTimeInstance
private abbrev Trace := List (ℕ × ℕ)
private abbrev Cert := ℕ × List ℕ × List ℕ × List ℕ × List ℕ × Trace

private abbrev idx (w : Cert) := w.2.1
private abbrev start (w : Cert) (j : ℕ) := w.2.2.1.getD j 0
private abbrev finish (w : Cert) (j : ℕ) := w.2.2.2.1.getD j 0
private abbrev subtotal (w : Cert) (j : ℕ) := w.2.2.2.2.1.getD j 0
private abbrev traceOf (w : Cert) := w.2.2.2.2.2
private abbrev job (i : Inst) (j : ℕ) := i.2.1.getD j (0, 0)
private abbrev rate (i : Inst) := (job i 0).2

-- A trace contains the partial products along the binary expansion of the total.
private def Steps (d : ℕ) (m : Trace) : Prop :=
  ∀ p ∈ m, (p.1 = 0 ∧ p.2 = 0) ∨ ∃ q ∈ m, q.1 < p.1 ∧
    ((q.1 + q.1 + 0 = p.1 ∧ q.2 + q.2 + 0 = p.2) ∨
     (q.1 + q.1 + 1 = p.1 ∧ q.2 + q.2 + d = p.2))

-- The predecessor check forces every index from 0 through n to occur, even if the
-- certificate is out of order. The last index is used for the final prefix sum only.
private def Ledger (i : Inst) (w : Cert) : Prop :=
  i.2.1.length = w.1 ∧ (∃ j ∈ idx w, j = w.1) ∧ subtotal w 0 = 0 ∧
  (∀ j ∈ idx w, j = 0 ∨ ∃ k ∈ idx w, k + 1 + 0 = j ∧
    subtotal w k + finish w k + 0 = subtotal w j ∧
    start w k + (job i k).1 + 0 = finish w k) ∧
  Steps (rate i) (traceOf w) ∧
  ∃ p ∈ traceOf w, p.1 = subtotal w w.1 ∧ p.2 ≤ i.2.2.1

private def Each (w : Cert) (P : ℕ → Prop) := ∀ j ∈ idx w, j < w.1 → P j

private def Edge (i : Inst) (a b : ℕ) := ∃ p ∈ i.2.2.2, p.1 = a ∧ p.2 = b

private def Cover (i : Inst) (w : Cert) (a b : ℕ) :=
  Edge i a b ∧ Each w fun c => ¬ (Edge i a c ∧ Edge i c b)

private def Shape (i : Inst) (w : Cert) :=
  i.1 = 2 ∧ 0 < i.2.2.1 ∧
  (∀ p ∈ i.2.1, 0 < p.1 ∧ 0 < p.2 ∧ p.2 = rate i) ∧
  (∀ p ∈ i.2.2.2, p.1 < w.1 ∧ p.2 < w.1) ∧
  (Each w fun a => ¬ Edge i a a) ∧
  (Each w fun a => Each w fun b => Each w fun c => Edge i a b → Edge i b c → Edge i a c) ∧
  ((Each w fun a => Each w fun b => Each w fun c => Cover i w a b → Cover i w a c → b = c) ∨
   (Each w fun a => Each w fun b => Each w fun c => Cover i w b a → Cover i w c a → b = c))

private def Active (w : Cert) (u a : ℕ) := start w a ≤ u ∧ u < finish w a

private def Timing (i : Inst) (w : Cert) :=
  (Each w fun a => Each w fun b => Edge i a b → finish w a ≤ start w b) ∧
  Each w fun j => Each w fun a => Each w fun b => Each w fun c =>
    Active w (start w j) a → Active w (start w j) b → Active w (start w j) c →
    a = b ∨ a = c ∨ b = c

private def Accept (z : Inst × Cert) :=
  Ledger z.1 z.2 ∧ Shape z.1 z.2 ∧ Timing z.1 z.2

local macro "checkFields" : tactic => `(tactic|
  repeat' first
    | apply Test.and | apply Test.or | apply Test.all | apply Test.ex
    | apply Test.not | apply Test.imp | apply Test.count | apply Test.balance
    | apply Test.eq | apply Test.lt | apply Test.le | apply Reads.self | apply Reads.const
    | apply Reads.lookup | apply Reads.fst | apply Reads.snd)

private theorem ledgerTest : Test (fun z : Inst × Cert => Ledger z.1 z.2) := by
  unfold Ledger Steps rate job idx start finish traceOf subtotal
  checkFields

private theorem shapeTest : Test (fun z : Inst × Cert => Shape z.1 z.2) := by
  unfold Shape Cover Edge Each idx rate job
  checkFields

private theorem timingTest : Test (fun z : Inst × Cert => Timing z.1 z.2) := by
  unfold Timing Each Edge Active idx start finish
  checkFields

/-! ### Correctness of the tests -/

variable {i : Inst} {w : Cert}

private theorem Steps.product {d : ℕ} {m : Trace} (h : Steps d m) (p : ℕ × ℕ) (hp : p ∈ m) :
    p.1 * d = p.2 := by
  induction p using WellFounded.induction (measure (fun q : ℕ × ℕ => q.1)).wf with
  | h p ih =>
    rcases h p hp with ⟨hx, hy⟩ | ⟨q, hq, hlt, he | ho⟩
    · rw [hx, hy, zero_mul]
    · rw [← he.1, Nat.add_zero, Nat.add_mul, ih q hlt hq, he.2.symm, Nat.add_zero]
    · rw [← ho.1, Nat.add_mul, Nat.add_mul, ih q hlt hq, one_mul, ho.2]

private theorem Ledger.prev (h : Ledger i w) {k : ℕ} (hk : k + 1 ∈ idx w) :
    k ∈ idx w ∧ subtotal w k + finish w k = subtotal w (k + 1) ∧
      start w k + (job i k).1 = finish w k := by
  rcases h.2.2.2.1 _ hk with hn | ⟨j, hj, he, hc, hf⟩
  · omega
  · have : j = k := by omega
    subst j
    exact ⟨hj, hc, hf⟩

private theorem Ledger.contains (h : Ledger i w) (k : ℕ) (hk : k ≤ w.1) : k ∈ idx w := by
  induction hk using Nat.decreasingInduction with
  | self => obtain ⟨j, hj, he⟩ := h.2.1; exact he ▸ hj
  | of_succ k _ ih => exact (h.prev ih).1

private theorem Ledger.each (h : Ledger i w) (P : ℕ → Prop) :
    Each w P ↔ ∀ t : Task i, P t.val := by
  constructor
  · intro hall t
    have ht : t.val < w.1 := by rw [← h.1]; exact t.isLt
    exact hall _ (h.contains _ ht.le) ht
  · intro hall j _ hj
    exact hall ⟨j, h.1.symm ▸ hj⟩

private theorem edge_iff (a b : Task i) : Edge i a b ↔ Prec i a b := by
  constructor
  · rintro ⟨⟨x, y⟩, h, rfl, rfl⟩
    exact h
  · exact fun h => ⟨_, h, rfl, rfl⟩

private theorem Ledger.cover (h : Ledger i w) (a b : Task i) :
    Cover i w a b ↔ ImmediatePredecessor i a b := by
  simp only [Cover, h.each, edge_iff, ImmediatePredecessor]

private theorem job_get (t : Task i) : job i t = i.2.1.get t :=
  List.getD_eq_getElem _ _ t.isLt

private theorem rate_eq {p : ℕ × ℕ} (hp : p ∈ i.2.1)
    (he : ∀ a ∈ i.2.1, ∀ b ∈ i.2.1, a.2 = b.2) : p.2 = rate i := by
  have h0 : 0 < i.2.1.length := List.length_pos_of_mem hp
  unfold rate job
  rw [List.getD_eq_getElem _ _ h0]
  exact he p hp _ (List.getElem_mem h0)

private theorem Ledger.shape (h : Ledger i w) : Shape i w ↔ WellFormed i := by
  simp only [Shape, h.each, h.cover, edge_iff, Fin.val_inj, ← h.1]
  constructor
  · rintro ⟨hm, hk, hp, hr, hir, htr, ht⟩
    exact ⟨⟨hm.symm ▸ (by decide : 0 < 2), fun p a => ⟨(hp p a).1, (hp p a).2.1⟩, hk⟩,
      hm, fun p a q b => (hp p a).2.2.trans (hp q b).2.2.symm, hr,
      { irrefl := hir, trans := htr }, ht⟩
  · rintro ⟨⟨_, hp, hk⟩, hm, he, hr, ho, ht⟩
    exact ⟨hm, hk, fun p a => ⟨(hp p a).1, (hp p a).2, rate_eq a he⟩, hr,
      ho.irrefl, ho.trans, ht⟩

private abbrev schedule (i : Inst) (w : Cert) (t : Task i) := start w t

private theorem Ledger.finish_eq (h : Ledger i w) (t : Task i) :
    finish w t = schedule i w t + taskLength (toParent i) t := by
  have ht : t.val + 1 ≤ w.1 := by rw [← h.1]; exact t.isLt
  rw [← (h.prev (h.contains _ ht)).2.2, job_get t]
  rfl

private theorem Ledger.active (h : Ledger i w) (u : ℕ) (a : Task i) :
    Active w u a ↔ a ∈ running (toParent i) (schedule i w) u := by
  simp only [Active, h.finish_eq, running, Finset.mem_filter, Finset.mem_univ, true_and]

-- If three tasks overlap, they still overlap at the latest start among the running tasks.
private theorem Ledger.timing (h : Ledger i w) (hm : i.1 = 2) :
    Timing i w ↔ (∀ u, (running (toParent i) (schedule i w) u).card ≤ i.1) ∧
      ∀ a b : Task i, Prec i a b → schedule i w a + taskLength (toParent i) a ≤ schedule i w b := by
  simp only [Timing, h.each, edge_iff, h.finish_eq, h.active, Fin.val_inj, hm]
  rw [and_comm]
  apply and_congr_left'
  constructor
  · intro hc u
    by_contra! hbig
    obtain ⟨a, b, c, ha, hb, hc', hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp hbig
    obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image _ (schedule i w) ⟨a, ha⟩
    have hju := (Finset.mem_filter.mp hj).2.1
    have keep (k : Task i) (hk : k ∈ running (toParent i) (schedule i w) u) :
        k ∈ running (toParent i) (schedule i w) (start w j) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmax k hk,
        lt_of_le_of_lt hju (Finset.mem_filter.mp hk).2.2⟩
    exact (hc j a b c (keep a ha) (keep b hb) (keep c hc')).elim hab (fun e => e.elim hac hbc)
  · intro hc j a b c ha hb hd
    by_contra! hn
    exact (not_lt.mpr (hc (start w j)))
      (Finset.two_lt_card_iff.mpr ⟨a, b, c, ha, hb, hd, hn.1, hn.2.1, hn.2.2⟩)

private abbrev total (f : ℕ → ℕ) (n : ℕ) := ∑ j ∈ Finset.range n, f j

private theorem weighted_eq (hw : WellFormed i) (σ : Task i → ℕ) (f : ℕ → ℕ)
    (hf : ∀ t : Task i, f t = σ t + taskLength (toParent i) t) :
    weightedCompletionTime (toParent i) σ = total f i.2.1.length * rate i := by
  unfold total
  rw [← Fin.sum_univ_eq_sum_range, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro t _
  have he : weight (toParent i) t = rate i := rate_eq (List.get_mem _ t) hw.2.2.1
  rw [hf, he]

private theorem sound (ha : Accept (i, w)) :
    WellFormed i ∧ TwoProcessorTreePrecedenceCompletionTimeFeasible i := by
  obtain ⟨hl, hs, ht⟩ := ha
  have hw := hl.shape.mp hs
  obtain ⟨hc, hp⟩ := (hl.timing hw.2.1).mp ht
  refine ⟨hw, schedule i w, hc, hp, ?_⟩
  have sums (k : ℕ) (hk : k ≤ w.1) : total (finish w) k = subtotal w k := by
    induction k with
    | zero => rw [hl.2.2.1]; simp [total]
    | succ k ih =>
      rw [total, Finset.sum_range_succ, ← (hl.prev (hl.contains _ hk)).2.1, ← ih (by omega)]
  obtain ⟨hsteps, p, hm, he, hb⟩ := hl.2.2.2.2
  rw [weighted_eq hw _ _ hl.finish_eq, hl.1, sums _ le_rfl, ← he, hsteps.product p hm]
  exact hb

/-! ### Short certificates -/

-- Each descent removes one binary digit. Both columns stay within the same bit bound.
private theorem shortTrace (d n L : ℕ) (hn : n.size ≤ L) (hd : (n * d).size ≤ L) :
    ∃ m : Trace, Steps d m ∧ (n, n * d) ∈ m ∧
      (bitEncode m).length ≤ (n.size + 1) * (6 * L + 3) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hz : n = 0
    · subst n
      refine ⟨[(0, 0)], by simp [Steps], by simp, ?_⟩
      change 3 ≤ (0 + 1) * (6 * L + 3)
      omega
    obtain ⟨b, k, rfl⟩ : ∃ b k, Nat.bit b k = n :=
      ⟨_, _, Nat.bit_decide_mod_two_eq_one_shiftRight_one n⟩
    have hk : k < Nat.bit b k := by rw [Nat.bit_val] at *; omega
    have hsize := Nat.size_bit hz
    obtain ⟨m, hm, hp, hl⟩ := ih k hk ((Nat.size_le_size hk.le).trans hn)
      ((Nat.size_le_size (Nat.mul_le_mul_right d hk.le)).trans hd)
    let p := (Nat.bit b k, Nat.bit b k * d)
    refine ⟨p :: m, ?_, List.mem_cons_self, ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · refine Or.inr ⟨(k, k * d), List.mem_cons_of_mem _ hp, hk, ?_⟩
        cases b
        · left; simp [p, two_mul, Nat.add_mul]
        · right; simp [p, two_mul, Nat.add_mul]
      · rcases hm q hq with z | ⟨r, hr, hs⟩
        · exact Or.inl z
        · exact Or.inr ⟨r, List.mem_cons_of_mem _ hr, hs⟩
    · change (delimit (bitEncode p) ++ bitEncode m).length ≤ _
      rw [List.length_append, length_delimit, BinaryNatEncoding.bitEncode_pair_nat_length,
        hsize, Nat.succ_mul (k.size + 1) (6 * L + 3)]
      dsimp only [p]
      omega

private def table (f : ℕ → ℕ) (n : ℕ) := (List.range n).map f

private theorem table_at {n j : ℕ} (f : ℕ → ℕ) (hj : j < n) : (table f n).getD j 0 = f j := by
  unfold table
  rw [List.getD_eq_getElem _ _ (by simpa), List.getElem_map, List.getElem_range]

private def record (n : ℕ) (s f : ℕ → ℕ) (m : Trace) : Cert :=
  (n, List.range (n + 1), table s n, table f n, table (total f) (n + 1), m)

private theorem record_ledger {s f : ℕ → ℕ} {m : Trace}
    (hf : ∀ j < i.2.1.length, s j + (job i j).1 = f j) (hm : Steps (rate i) m)
    (hp : (total f i.2.1.length, total f i.2.1.length * rate i) ∈ m)
    (hb : total f i.2.1.length * rate i ≤ i.2.2.1) :
    Ledger i (record i.2.1.length s f m) := by
  refine ⟨rfl, ⟨_, List.mem_range.mpr (Nat.lt_succ_self _), rfl⟩, ?_, ?_, hm, ⟨_, hp, ?_, hb⟩⟩
  · change (table (total f) (i.2.1.length + 1)).getD 0 0 = 0
    rw [table_at _ (Nat.succ_pos _)]
    simp [total]
  · intro j hj
    cases j with
    | zero => exact Or.inl rfl
    | succ j =>
      have hj' : j < i.2.1.length := Nat.lt_of_succ_lt_succ (List.mem_range.mp hj)
      have hj'' := Nat.lt_succ_of_lt hj'
      refine Or.inr ⟨j, List.mem_range.mpr hj'', rfl, ?_, ?_⟩
      · simp only [record, subtotal, finish, table_at _ hj', table_at _ hj'',
          table_at _ (Nat.succ_lt_succ hj'), total, Finset.sum_range_succ, Nat.add_zero]
      · simp only [record, start, finish, table_at _ hj', hf _ hj', Nat.add_zero]
  · exact (table_at (total f) (Nat.lt_succ_self i.2.1.length)).symm

private theorem record_size {n L : ℕ} {s f : ℕ → ℕ} {m : Trace}
    (hn : n ≤ L) (hs : ∀ j < n, s j ≤ f j) (hf : (total f n).size ≤ L)
    (hm : (bitEncode m).length ≤ (L + 1) * (6 * L + 3)) :
    (bitEncode (record n s f m)).length ≤ 16 * ((L + 1) * (6 * L + 3)) := by
  have size (j : ℕ) (hj : j ≤ n) : j.size ≤ L :=
    (Nat.size_le.mpr Nat.lt_two_pow_self).trans (hj.trans hn)
  have ht (j : ℕ) (hj : j < n) : f j ≤ total f n :=
    Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hj)
  have col (l : List ℕ) (hl : l.length ≤ L + 1) (h : ∀ a ∈ l, a.size ≤ L) :
      (bitEncode l).length ≤ (L + 1) * (6 * L + 3) :=
    (list_nat_encode_length_le l L h).trans (Nat.mul_le_mul hl (by omega))
  have indices := col (List.range (n + 1)) (by simpa) (fun a ha =>
    size a (Nat.le_of_lt_succ (List.mem_range.mp ha)))
  have entries (g : ℕ → ℕ) (k : ℕ) (hk : k ≤ n + 1) (hg : ∀ j < k, g j ≤ total f n) :
      (bitEncode (table g k)).length ≤ (L + 1) * (6 * L + 3) := by
    apply col _ (by simp [table]; omega)
    intro a ha
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
    exact (Nat.size_le_size (hg _ (List.mem_range.mp hj))).trans hf
  have ss := entries s n (Nat.le_succ _) fun j hj => (hs j hj).trans (ht j hj)
  have ff := entries f n (Nat.le_succ _) ht
  have tt := entries (total f) (n + 1) le_rfl fun _ hj =>
    Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_of_lt_succ hj))
  have pair {A B : Type} [BitstringEncoding A] [BitstringEncoding B] (a : A) (b : B) :
      (bitEncode (a, b)).length = 2 * (bitEncode a).length + 1 + (bitEncode b).length := by
    change (delimit (bitEncode a) ++ bitEncode b).length = _
    rw [List.length_append, length_delimit]
  have lo : 6 * L + 3 ≤ (L + 1) * (6 * L + 3) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have := size n le_rfl
  simp only [record, pair, BinaryNatEncoding.length_bitEncode]
  omega

private theorem complete {L : ℕ} (hn : i.2.1.length ≤ L) (hk : i.2.2.1.size ≤ L)
    (hw : WellFormed i) (hy : TwoProcessorTreePrecedenceCompletionTimeFeasible i) :
    ∃ w : Cert, (bitEncode w).length ≤ 16 * ((L + 1) * (6 * L + 3)) ∧ Accept (i, w) := by
  obtain ⟨σ, hc, hp, hb⟩ := hy
  let s (j : ℕ) := if h : j < i.2.1.length then σ ⟨j, h⟩ else 0
  let f (j : ℕ) := s j + (job i j).1
  have hs (t : Task i) : s t = σ t := dite_eq_left t.isLt
  have hf (t : Task i) : f t = σ t + taskLength (toParent i) t := by
    unfold f
    rw [hs t, job_get t]
    rfl
  have hu : total f i.2.1.length ≤ weightedCompletionTime (toParent i) σ := by
    unfold total weightedCompletionTime
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_le_sum
    intro t _
    rw [hf t]
    exact Nat.le_mul_of_pos_right _ (hw.1.2.1 _ (List.get_mem _ t)).2
  have hl := (Nat.size_le_size (hu.trans hb)).trans hk
  rw [weighted_eq hw σ f hf] at hb
  obtain ⟨m, hm, ht, hlen⟩ := shortTrace (rate i) _ L hl ((Nat.size_le_size hb).trans hk)
  have h := record_ledger (s := s) (f := f) (fun _ _ => rfl) hm ht hb
  refine ⟨_, record_size hn (fun _ _ => Nat.le_add_right _ _) hl
    (hlen.trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ hl))), h, h.shape.mpr hw, ?_⟩
  apply (h.timing hw.2.1).mpr
  have he : schedule i (record i.2.1.length s f m) = σ :=
    funext fun t => (table_at s t.isLt).trans (hs t)
  rw [he]
  exact ⟨hc, hp⟩

/-! ### From decoded tests to the bit-string language -/

private theorem verifier : ∃ v : Bits × Bits → Bool, IsPolyTime v ∧ ∀ x y,
    v (x, y) = true ↔ ∃ i w, bitDecode x = some i ∧ bitDecode y = some w ∧ Accept (i, w) := by
  have hd : PolyDecodable (Inst × Cert) := by
    repeat' first | apply polyDecodable_prod | apply polyDecodable_list | exact polyDecodable_nat
  have ht : Test Accept := ledgerTest.and (shapeTest.and timingTest)
  obtain ⟨r, hr, hs⟩ := ht
  let packed (q : Bits × Bits) := delimit q.1 ++ q.2
  let check (u : Bits) := (bitDecode (α := Inst × Cert) u).isSome && r u
  refine ⟨fun q => check (packed q), ?_, ?_⟩
  · have hu : IsPolyTime unframeBits := polyBlocks _ _ _
    have pack := polyPack (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)
    apply polyFromRaw (IsPolyTime.combine Bool.and (hd _ pack) (pack.comp hr))
    rintro ⟨x, y⟩
    change check (delimit (unframeBits (firstFrame (delimit (bitEncode x) ++ bitEncode y))) ++
      unframeBits (afterFrame (delimit (bitEncode x) ++ bitEncode y))) = check (delimit x ++ y)
    simp [unframeBits_encode]
  · intro x y
    change check (delimit x ++ y) = true ↔ _
    unfold check
    rw [Bool.and_eq_true, Option.isSome_iff_exists]
    constructor
    · rintro ⟨⟨⟨i, w⟩, h⟩, hv⟩
      have hp := decode_pair_fields h
      rw [firstFrame_delimit, afterFrame_delimit] at hp
      exact ⟨i, w, hp.1, hp.2, (hs _ _ h).mp hv⟩
    · rintro ⟨i, w, hx, hy, ha⟩
      have h := decodeContext hx hy
      exact ⟨⟨_, h⟩, (hs _ _ h).mpr ha⟩

private theorem budget_size {x : Bits} (hx : bitDecode x = some i) :
    i.2.2.1.size ≤ x.length + 1 := by
  obtain ⟨a, y, rfl, _, hy⟩ := decoded_pair_parts hx
  obtain ⟨b, z, rfl, _, hz⟩ := decoded_pair_parts hy
  obtain ⟨c, r, rfl, hc, _⟩ := decoded_pair_parts hz
  have he : decodeNat c = i.2.2.1 := Option.some.inj hc
  have h := length_normalizeNat_le c
  rw [normalizeNat_eq_encode_decode, he, BinaryNatEncoding.length_encodeNat] at h
  simp only [List.length_append, length_delimit]
  omega

/-- **TWO-PROCESSOR TREE-PRECEDENCE SCHEDULING TO MINIMIZE TOTAL COMPLETION TIME belongs to NP.**
A yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem twoProcessorTreePrecedenceCompletionTime_mem_NP :
    twoProcessorTreePrecedenceCompletionTimeDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨v, hv, he⟩ := verifier
  let L : Polynomial ℕ := Polynomial.X + 1
  refine ⟨16 * ((L + 1) * (6 * L + 3)), v, hv, ?_⟩
  intro x
  unfold twoProcessorTreePrecedenceCompletionTimeDec
  cases hx : bitDecode (α := Inst) x with
  | none => simp [he, hx]
  | some i =>
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hy⟩
      obtain ⟨w, hlen, ha⟩ := complete (Nat.le_succ_of_le (decoded_middle_list_length_le hx))
        (budget_size hx) hw hy
      exact ⟨bitEncode w, by simpa [L] using hlen,
        (he _ _).mpr ⟨i, w, hx, bitDecode_bitEncode w, ha⟩⟩
    · rintro ⟨y, _, hy⟩
      obtain ⟨j, w, hj, _, ha⟩ := (he x y).mp hy
      have : j = i := Option.some.inj (hj.symm.trans hx)
      subst j
      exact sound ha

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorTreePrecedenceCompletionTime

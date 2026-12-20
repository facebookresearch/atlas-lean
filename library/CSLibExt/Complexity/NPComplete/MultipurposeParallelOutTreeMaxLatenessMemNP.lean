/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultipurposeParallelOutTreeMaxLatenessDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.NatPair
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith

/-!
# NP membership for unit-time multipurpose parallel scheduling with out-tree precedence

The certificate lists the job indices, and for each job its machine, start, the two sums
compared in the lateness test, and all its strict descendants. The start times give a
strict ranking on arcs. Thus a local last-arc equation determines the descendant relation
uniquely, even in the presence of redundant arcs. We test uniqueness of immediate
predecessors in that relation, not uniqueness of incoming arcs.

The polynomial-time checks below work on any decodable representation, not just on the
output of the encoder. Separate decoding guards reject malformed strings.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelOutTreeMaxLateness

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MultiPurposeJobShopThreeJobs (Operation opLength eligible)
open UnitFlowShopPrecedenceMakespan (Prec)
open MultiprocessorTaskFlowShopTreeLateness (ImmediatePredecessor)

/-! ### Composing checks on decoded data -/

private abbrev Word := List Bool

section Checks

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

private def Reads (f : α → β) : Prop :=
  ∃ r : Word → Word, IsPolyTime r ∧ ∀ s x, bitDecode s = some x → bitDecode (r s) = some (f x)

private def Checks (p : α → Prop) : Prop :=
  ∃ r : Word → Bool, IsPolyTime r ∧ ∀ s x, bitDecode s = some x → (r s = true ↔ p x)

private theorem Reads.input : Reads (fun x : α => x) :=
  ⟨id, ⟨Turing.idComputableInPolyTime bitEncode⟩, fun _ _ h => h⟩

private theorem Reads.const (a : β) : Reads (fun _ : α => a) :=
  ⟨_, polyConst (bitEncode a), fun _ _ _ => bitDecode_bitEncode a⟩

private theorem Reads.fst {f : α → β × γ} (h : Reads f) : Reads (fun x => (f x).1) := by
  obtain ⟨_, hr, hs⟩ := h
  exact ⟨_, hr.comp polyFirstFrame, fun s x hx => (decode_pair_fields (hs s x hx)).1⟩

private theorem Reads.snd {f : α → β × γ} (h : Reads f) : Reads (fun x => (f x).2) := by
  obtain ⟨_, hr, hs⟩ := h
  exact ⟨_, hr.comp polyAfterFrame, fun s x hx => (decode_pair_fields (hs s x hx)).2⟩

private theorem Reads.nat {f : α → ℕ} (h : Reads f) :
    ∃ r : Word → Word, IsPolyTime r ∧ ∀ s x, bitDecode s = some x → decodeNat (r s) = f x := by
  obtain ⟨_, hr, hs⟩ := h
  exact ⟨_, hr, fun s x hx => Option.some.inj (hs s x hx)⟩

private theorem Reads.lookup {l : α → List β} {j : α → ℕ} (hl : Reads l) (hj : Reads j) (d : β) :
    Reads (fun x => (l x).getD (j x) d) := by
  obtain ⟨u, hu, su⟩ := hl
  obtain ⟨v, hv, sv⟩ := hj.nat
  refine ⟨_, polyIte (polyFrameLt hv hu) (polyFrameAt hv hu) (polyConst (bitEncode d)), ?_⟩
  intro s x hx
  have h := su s x hx
  simp only [frameLt_decode h, ← sv s x hx]
  by_cases hj' : decodeNat (v s) < (l x).length
  · rw [ite_eq_left (decide_eq_true hj'), List.getD_eq_getElem _ _ hj']
    exact frameAt_decode h hj'
  · simp [hj']

variable {p q : α → Prop} {a b c : α → ℕ}

private theorem Checks.and (hp : Checks p) (hq : Checks q) : Checks (fun x => p x ∧ q x) := by
  obtain ⟨_, hf, sf⟩ := hp
  obtain ⟨_, hg, sg⟩ := hq
  refine ⟨_, IsPolyTime.combine Bool.and hf hg, fun s x hx => ?_⟩
  rw [Bool.and_eq_true, sf s x hx, sg s x hx]

private theorem Checks.neg (hp : Checks p) : Checks (fun x => ¬ p x) := by
  obtain ⟨_, hf, sf⟩ := hp
  refine ⟨_, polyNotB hf, fun s x hx => ?_⟩
  simp [← sf s x hx]

private theorem Checks.imp (hp : Checks p) (hq : Checks q) : Checks (fun x => p x → q x) := by
  classical
  simpa only [not_and, not_not] using (hp.and hq.neg).neg

private theorem Checks.or (hp : Checks p) (hq : Checks q) : Checks (fun x => p x ∨ q x) := by
  classical
  simpa only [imp_iff_not_or, not_not] using hp.neg.imp hq

private theorem Checks.iff (hp : Checks p) (hq : Checks q) : Checks (fun x => p x ↔ q x) := by
  simp only [iff_iff_implies_and_implies]
  exact (hp.imp hq).and (hq.imp hp)

private theorem decodePack {s t : Word} {x : α} {y : β}
    (hx : bitDecode s = some x) (hy : bitDecode t = some y) :
    bitDecode (delimit s ++ t) = some (x, y) := by
  rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit]
  simp [hx, hy]

private theorem Checks.all {l : α → List β} {P : α → β → Prop} (hl : Reads l)
    (hp : Checks fun z : α × β => P z.1 z.2) : Checks (fun x => ∀ y ∈ l x, P x y) := by
  classical
  obtain ⟨u, hu, su⟩ := hl
  obtain ⟨v, hv, sv⟩ := hp
  have hi : IsPolyTime (id : Word → Word) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  refine ⟨_, polyAllF (P := fun s t => v (delimit s ++ t))
    ((polyPack polyFirstFrame polyAfterFrame).comp hv) hi hu, fun s x hx => ?_⟩
  rw [allF_decode (Q := fun y => decide (P x y)) (su s x hx) (by
    intro t y hy
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact sv _ _ (decodePack hx hy))]
  simp

private theorem Checks.ex {l : α → List β} {P : α → β → Prop} (hl : Reads l)
    (hp : Checks fun z : α × β => P z.1 z.2) : Checks (fun x => ∃ y ∈ l x, P x y) := by
  classical
  simpa using (Checks.all (P := fun x y => ¬ P x y) hl hp.neg).neg

private theorem Checks.count {l : α → List β} (hl : Reads l) (ha : Reads a) :
    Checks (fun x => (l x).length = a x) := by
  obtain ⟨_, hu, su⟩ := hl
  obtain ⟨_, hv, sv⟩ := ha.nat
  refine ⟨_, polyFrameCountEq hv hu, fun s x hx => ?_⟩
  rw [frameCountEq_decode (su s x hx), sv s x hx, decide_eq_true_eq]

private theorem Checks.eq (ha : Reads a) (hb : Reads b) : Checks (fun x => a x = b x) := by
  obtain ⟨_, hu, su⟩ := ha.nat
  obtain ⟨_, hv, sv⟩ := hb.nat
  refine ⟨_, polyNatEq hu hv, fun s x hx => ?_⟩
  rw [decide_eq_true_eq, su s x hx, sv s x hx]

private theorem Checks.lt (ha : Reads a) (hb : Reads b) : Checks (fun x => a x < b x) := by
  obtain ⟨_, hu, su⟩ := ha.nat
  obtain ⟨_, hv, sv⟩ := hb.nat
  refine ⟨_, polyNatLt hu hv, fun s x hx => ?_⟩
  rw [decide_eq_true_eq, su s x hx, sv s x hx]

-- Select both entries in a SUBSET-SUM instance. Normalization matters for noncanonical inputs.
private theorem Checks.sum (ha : Reads a) (hb : Reads b) (hc : Reads c) :
    Checks (fun x => a x + b x = c x) := by
  obtain ⟨u, hu, su⟩ := ha.nat
  obtain ⟨v, hv, sv⟩ := hb.nat
  obtain ⟨w, hw, sw⟩ := hc.nat
  have norm := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have enc : IsPolyTime fun s => Cslib.Complexity.Karp.encodeSS
      [decodeNat (u s), decodeNat (v s)] (decodeNat (w s)) := by
    simpa [Function.comp_def, Cslib.Complexity.Karp.encodeSS,
      Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode] using
      polyPack (hw.comp norm) (polyPack (hu.comp norm) ((hv.comp norm).comp polyDelimit))
  refine ⟨_, (polyPair enc (polyConst [true, true])).comp
    Cslib.Complexity.Karp.isPolyTime_ssCheck, fun s x hx => ?_⟩
  simp [Cslib.Complexity.Karp.SSVerify.ssCheck_encode,
    Cslib.Complexity.Karp.SSVerify.pick, su s x hx, sv s x hx, sw s x hx]

private theorem Reads.weaken (h : Reads a) : Reads (fun z : α × β => a z.1) := by
  obtain ⟨_, hu, su⟩ := h
  exact ⟨_, polyFirstFrame.comp hu, fun _ _ hx => su _ _ (decode_pair_fields hx).1⟩

private theorem Checks.mem {l : α → List ℕ} (ha : Reads a) (hl : Reads l) :
    Checks (fun x => a x ∈ l x) := by
  have h : Checks (fun x => ∃ y ∈ l x, a x = y) := by
    apply Checks.ex hl
    exact Checks.eq ha.weaken Reads.input.snd
  simpa using h

private theorem Checks.arc {l : α → List (ℕ × ℕ)} (ha : Reads a) (hb : Reads b) (hl : Reads l) :
    Checks (fun x => (a x, b x) ∈ l x) := by
  have h : Checks (fun x => ∃ y ∈ l x, (a x, b x) = y) := by
    simp only [Prod.ext_iff]
    apply Checks.ex hl
    exact (Checks.eq ha.weaken Reads.input.snd.fst).and (Checks.eq hb.weaken Reads.input.snd.snd)
  simpa using h

end Checks

/-! ### The certificate and the local tests -/

private abbrev Inst := MultipurposeParallelOutTreeMaxLatenessInstance
private abbrev Row := ℕ × ℕ × ℕ × ℕ × List ℕ
private abbrev Cert := ℕ × List ℕ × List Row

private def row (w : Cert) (j : ℕ) : Row := w.2.2.getD j (0, 0, 0, 0, [])
private def start (w : Cert) (j : ℕ) := (row w j).2.1
private def reaches (w : Cert) (j k : ℕ) := k ∈ (row w j).2.2.2.2

private def covers (w : Cert) (j k : ℕ) : Prop :=
  reaches w j k ∧ ∀ c ∈ w.2.1, ¬ (reaches w j c ∧ reaches w c k)

-- Membership in the supplied index list must be exactly the interval [0,n).
private def indices (w : Cert) : Prop :=
  0 ∈ w.2.1 ∧ ∀ j ∈ w.2.1, j < w.1 ∧ (j + 1 = w.1 ∨ ∃ k ∈ w.2.1, j + 1 = k)

private def shape (i : Inst) (w : Cert) : Prop :=
  indices w ∧ i.1.2.1.length = w.1 ∧ i.2.2.1.length = w.1 ∧ w.2.2.length = w.1 ∧
    i.1.2.2 = 0 ∧ (∀ job ∈ i.1.2.1, job.length = 1) ∧
    ∀ e ∈ i.2.1, e.1 < w.1 ∧ e.2 < w.1

private def localTest (i : Inst) (w : Cert) (j : ℕ) : Prop :=
  (∀ o ∈ i.1.2.1.getD j [], o.1 = 1 ∧ (row w j).1 ∈ o.2 ∧
    ∀ m ∈ o.2, 0 < m ∧ ¬ i.1.1 < m) ∧
  start w j + i.2.2.2.2 = (row w j).2.2.1 ∧
  i.2.2.1.getD j 0 + i.2.2.2.1 = (row w j).2.2.2.1 ∧
  (row w j).2.2.1 < (row w j).2.2.2.1

private def pairTest (i : Inst) (w : Cert) (j k : ℕ) : Prop :=
  ((row w j).1 = (row w k).1 → start w j = start w k → j = k) ∧
  ((j, k) ∈ i.2.1 → start w j < start w k) ∧
  (reaches w j k ↔ (j, k) ∈ i.2.1 ∨ ∃ c ∈ w.2.1, reaches w j c ∧ (c, k) ∈ i.2.1) ∧
  ∀ b ∈ w.2.1, covers w j k → covers w b k → j = b

private def valid (i : Inst) (w : Cert) : Prop :=
  shape i w ∧ (∀ j ∈ w.2.1, localTest i w j) ∧ ∀ j ∈ w.2.1, ∀ k ∈ w.2.1, pairTest i w j k

private theorem checksValid : Checks (fun z : Inst × Cert => valid z.1 z.2) := by
  unfold valid shape indices localTest pairTest covers reaches start row
  repeat' first
    | apply Checks.and | apply Checks.all | apply Checks.ex | apply Checks.or
    | apply Checks.iff | apply Checks.neg | apply Checks.imp | apply Checks.count
    | apply Checks.sum | apply Checks.eq | apply Checks.lt | apply Checks.arc | apply Checks.mem
    | apply Reads.input | apply Reads.const | apply Reads.fst | apply Reads.snd | apply Reads.lookup

/-! ### Soundness of the descendant table and the schedule -/

private abbrev Job (i : Inst) := Fin i.1.2.1.length

variable {i : Inst} {w : Cert}

private theorem shape.mem (h : shape i w) (j : Job i) : j.val ∈ w.2.1 := by
  have hj : j.val < w.1 := h.2.1 ▸ j.isLt
  generalize j.val = n at *
  induction n with
  | zero => exact h.1.1
  | succ n ih =>
    rcases (h.1.2 n (ih (by omega))).2 with he | ⟨k, hk, he⟩
    · omega
    · exact he.symm ▸ hk

private theorem shape.bound (h : shape i w) {j : ℕ} (hj : j ∈ w.2.1) :
    j < i.1.2.1.length := by rw [h.2.1]; exact (h.1.2 j hj).1

private theorem covers_iff (h : shape i w)
    (hr : ∀ a b : Job i, reaches w a b ↔ Relation.TransGen (Prec i.2.1) a b)
    (a b : Job i) : covers w a b ↔ ImmediatePredecessor i.2.1 a b := by
  unfold covers ImmediatePredecessor
  rw [hr a b]
  refine and_congr_right fun _ => ⟨fun hn c => ?_, fun hn c hc => ?_⟩
  · rw [← hr a c, ← hr c b]
    exact hn c (h.mem c)
  · let t : Job i := ⟨c, h.bound hc⟩
    have ht := hn t
    rw [← hr a t, ← hr t b] at ht
    exact ht

private theorem valid.pairs (h : valid i w) (a b : Job i) : pairTest i w a b :=
  h.2.2 a (h.1.mem a) b (h.1.mem b)

private theorem valid.paths (h : valid i w) (a b : Job i) :
    reaches w a b ↔ Relation.TransGen (Prec i.2.1) a b := by
  constructor
  · induction b using (measure (fun t : Job i => start w t)).wf.induction with
    | h b ih =>
      intro hab
      rcases (h.pairs a b).2.2.1.mp hab with e | ⟨c, hc, hac, e⟩
      · exact .single e
      · let t : Job i := ⟨c, h.1.bound hc⟩
        exact .tail (ih t ((h.pairs t b).2.1 e) hac) e
  · intro hab
    induction hab with
    | @single b hab => exact (h.pairs a b).2.2.1.mpr (.inl hab)
    | @tail c b _ e ih => exact (h.pairs a b).2.2.1.mpr (.inr ⟨c, h.1.mem c, ih, e⟩)

private theorem valid.operation (h : valid i w) (t : Operation i.1) :
    opLength i.1 t = 1 ∧ (row w t.1).1 ∈ eligible i.1 t ∧
      ∀ m ∈ eligible i.1 t, 0 < m ∧ ¬ i.1.1 < m := by
  have ho := (h.2.1 _ (h.1.mem t.1)).1
  rw [List.getD_eq_getElem _ _ t.1.isLt] at ho
  exact ho _ (List.get_mem _ t.2)

private theorem valid.sound (h : valid i w) :
    WellFormed i ∧ MultipurposeParallelOutTreeMaxLatenessFeasible i := by
  obtain ⟨hi, hn, hd, -, hz, hlen, he⟩ := h.1
  have props : ∀ job ∈ i.1.2.1, ∀ o ∈ job, o.1 = 1 ∧ o.2 ≠ [] ∧
      ∀ m ∈ o.2, 1 ≤ m ∧ m ≤ i.1.1 := by
    intro job hj o ho
    obtain ⟨j, hj', rfl⟩ := List.getElem_of_mem hj
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ho
    obtain ⟨hu, hm, hr⟩ := h.operation ⟨⟨j, hj'⟩, ⟨k, hk⟩⟩
    exact ⟨hu, List.ne_nil_of_mem hm, fun m hmem =>
      ⟨(hr m hmem).1, Nat.le_of_not_gt (hr m hmem).2⟩⟩
  have len (j : Job i) : (i.1.2.1.get j).length = 1 := hlen _ (List.get_mem _ j)
  have unit (t : Operation i.1) := (h.operation t).1
  constructor
  · refine ⟨⟨rfl, fun job hj => List.ne_nil_of_length_pos (by rw [hlen job hj]; decide),
      fun job hj o ho => (props job hj o ho).2.1, fun job hj o ho => (props job hj o ho).2.2⟩,
      List.ne_nil_of_length_pos (hn.symm ▸ (hi.2 0 hi.1).1),
      fun job hj => ⟨hlen job hj, fun o ho => (props job hj o ho).1⟩, hz, hd.trans hn.symm,
      ⟨by rw [hn]; exact he, ?_⟩, ?_⟩
    · intro j hj
      have lt : ∀ a b : Job i, Relation.TransGen (Prec i.2.1) a b → start w a < start w b := by
        intro a b hab
        induction hab with
        | @single b e => exact (h.pairs a b).2.1 e
        | @tail c b _ e ih => exact ih.trans ((h.pairs c b).2.1 e)
      exact (Nat.lt_irrefl _) (lt j j hj)
    · intro k a b ha hb
      exact Fin.ext ((h.pairs a k).2.2.2 b (h.1.mem b)
        ((covers_iff h.1 h.paths a k).2 ha) ((covers_iff h.1 h.paths b k).2 hb))
  · refine ⟨fun t => (row w t.1).1, fun t => start w t.1,
      ⟨fun t => (h.operation t).2.1, ?_, ?_⟩, ?_, ?_⟩
    · rintro ⟨a, u⟩ ⟨b, v⟩ hne hm _ _
      rw [unit, unit]
      have hn' : start w a ≠ start w b := by
        intro eq
        have ab : a = b := Fin.ext ((h.pairs a b).1 hm eq)
        subst b
        have : u = v := Fin.ext (by have := len a; omega)
        subst v
        exact hne rfl
      exact lt_or_gt_of_ne hn'
    · intro j k k' hk
      have := len j
      omega
    · intro t t' e
      rw [unit]
      exact (h.pairs t.1 t'.1).2.1 e
    · intro t
      obtain ⟨-, hs, hd', hl⟩ := h.2.1 _ (h.1.mem t.1)
      rw [unit]
      change start w t.1 + 1 + _ ≤ _
      omega

/-! ### A certificate from a schedule -/

open Classical in
private noncomputable def descendants (i : Inst) (a : Job i) : List ℕ :=
  ((List.finRange i.1.2.1.length).filter fun b =>
    decide (Relation.TransGen (Prec i.2.1) a b)).map Fin.val

private noncomputable def entry (i : Inst) (f g : Job i → ℕ) (j : Job i) : Row :=
  (f j, g j, g j + i.2.2.2.2, i.2.2.1.getD j 0 + i.2.2.2.1, descendants i j)

private noncomputable def certificate (i : Inst) (f g : Job i → ℕ) : Cert :=
  (i.1.2.1.length, List.range i.1.2.1.length, List.ofFn (entry i f g))

private theorem row_certificate (f g : Job i → ℕ) (j : Job i) :
    row (certificate i f g) j = entry i f g j := by
  unfold row certificate
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp

private theorem reaches_certificate (f g : Job i → ℕ) (j k : Job i) :
    reaches (certificate i f g) j k ↔ Relation.TransGen (Prec i.2.1) j k := by
  classical
  rw [reaches, row_certificate]
  change k.val ∈ descendants i j ↔ _
  simp [descendants, ← Fin.ext_iff]

private theorem certificate_shape (hw : WellFormed i) (f g : Job i → ℕ) :
    shape i (certificate i f g) := by
  obtain ⟨-, hne, hu, hz, hd, he, -⟩ := hw
  refine ⟨?_, rfl, hd, List.length_ofFn, hz, fun j hj => (hu j hj).1, he.1⟩
  simp only [indices, certificate, List.mem_range]
  refine ⟨List.length_pos_iff.mpr hne, fun j hj => ⟨hj, ?_⟩⟩
  rcases Nat.eq_or_lt_of_le hj with h | h
  · exact .inl h
  · exact .inr ⟨_, h, rfl⟩

private theorem complete (hw : WellFormed i)
    (hf : MultipurposeParallelOutTreeMaxLatenessFeasible i) :
    ∃ f g : Job i → ℕ, valid i (certificate i f g) := by
  obtain ⟨a, σ, hs, hp, hd⟩ := hf
  have len (j : Job i) := (hw.2.2.1 _ (List.get_mem i.1.2.1 j)).1
  let op (j : Job i) : Operation i.1 := ⟨j, ⟨0, by rw [len]; decide⟩⟩
  let f (j : Job i) := a (op j)
  let g (j : Job i) := σ (op j)
  let w := certificate i f g
  have hsh : shape i w := certificate_shape hw f g
  have hunit (j : Job i) : opLength i.1 (op j) = 1 :=
    (hw.2.2.1 _ (List.get_mem i.1.2.1 j)).2 _ (List.get_mem _ (op j).2)
  have hrow (j : Job i) : row w j = entry i f g j := row_certificate f g j
  have hstart (j : Job i) : start w j = σ (op j) := by rw [start, hrow]; rfl
  have hr := reaches_certificate (i := i) f g
  refine ⟨f, g, hsh, ?_, ?_⟩
  · suffices ∀ j : Job i, localTest i w j from fun j hj => this ⟨j, hsh.bound hj⟩
    intro j
    rw [localTest, hstart, hrow, List.getD_eq_getElem _ _ j.isLt]
    refine ⟨?_, rfl, rfl, ?_⟩
    · intro o ho
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ho
      have hk' : k = 0 := by
        have hl : i.1.2.1[j.val].length = 1 := len j
        omega
      subst k
      exact ⟨hunit j, hs.1 (op j), fun m hm =>
        let hm' := hw.1.2.2.2 _ (List.get_mem _ j) _ (List.get_mem _ (op j).2) m hm
        ⟨hm'.1, Nat.not_lt_of_le hm'.2⟩⟩
    · have h := hd (op j)
      rw [hunit] at h
      change σ (op j) + 1 + i.2.2.2.2 ≤ i.2.2.1.getD j 0 + i.2.2.2.1 at h
      change σ (op j) + i.2.2.2.2 < i.2.2.1.getD j 0 + i.2.2.2.1
      omega
  · suffices ∀ j k : Job i, pairTest i w j k from
      fun j hj k hk => this ⟨j, hsh.bound hj⟩ ⟨k, hsh.bound hk⟩
    intro j k
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hrow j, hrow k, hstart j, hstart k]
      intro hm ht
      by_contra hne
      have h := hs.2.1 (op j) (op k) (fun e => hne (congrArg (fun t => t.1.val) e)) hm
        (by rw [hunit]; decide) (by rw [hunit]; decide)
      rw [hunit, hunit, ht] at h
      omega
    · rw [hstart, hstart]
      intro e
      have h := hp (op j) (op k) e
      rw [hunit] at h
      exact h
    · rw [hr j k]
      constructor
      · intro h
        cases h with
        | single e => exact .inl e
        | @tail c _ hjc e => exact .inr ⟨c, hsh.mem c, (hr j c).mpr hjc, e⟩
      · rintro (e | ⟨c, hc, h, e⟩)
        · exact .single e
        · exact .tail ((hr j ⟨c, hsh.bound hc⟩).mp h) e
    · intro b hb hj hb'
      exact congrArg Fin.val (hw.2.2.2.2.2.2 k j ⟨b, hsh.bound hb⟩
        ((covers_iff hsh hr j k).mp hj) ((covers_iff hsh hr _ k).mp hb'))

/-! ### Bounding the encoded witness, including the descendant lists -/

private theorem decodedSize {x : Word} {m : ℕ} (h : bitDecode x = some m) :
    m.size ≤ x.length + 1 := by
  have he : decodeNat x = m := Option.some.inj h
  have hb := Cslib.Complexity.FramedCNF.length_normalizeNat_le x
  rwa [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, he,
    BinaryNatEncoding.length_encodeNat] at hb

private theorem inputBounds {x : Word} (hx : bitDecode x = some i) :
    i.1.2.1.length ≤ x.length + 2 ∧ i.1.1.size ≤ x.length + 2 ∧
      ∀ j : Job i, (i.2.2.1.getD j 0 + i.2.2.2.1).size ≤ x.length + 2 := by
  obtain ⟨⟨m, jobs, z⟩, arcs, dates, y, t⟩ := i
  obtain ⟨inst, r, h₁, hi, hr⟩ := decoded_pair_parts hx
  obtain ⟨mw, js, h₂, hm, hj⟩ := decoded_pair_parts hi
  obtain ⟨aw, dy, h₃, -, hd⟩ := decoded_pair_parts hr
  obtain ⟨ds, yt, h₄, hds, hy⟩ := decoded_pair_parts hd
  have hn := decoded_fst_list_length_le hj
  have hms := decodedSize hm
  have hys := NatPair.decoded_payload_length_le hy
  rw [BinaryNatEncoding.length_encodeNat, BinaryNatEncoding.length_encodeNat] at hys
  have hl : x.length = (delimit (delimit mw ++ js) ++ (delimit aw ++ (delimit ds ++ yt))).length :=
    by rw [h₁, h₂, h₃, h₄]
  simp only [List.length_append, length_delimit] at hl
  refine ⟨by dsimp; omega, by dsimp; omega, fun j => ?_⟩
  have hs := sum_le_of_decode (fun a : ℕ => a.size - 1)
    (fun b a h => Nat.sub_le_iff_le_add.mpr (decodedSize h)) hds
  have hdate : (dates.getD j 0).size ≤ x.length + 1 := by
    by_cases h : j.val < dates.length
    · rw [List.getD_eq_getElem _ _ h]
      have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun a : ℕ => a.size - 1)
        (List.getElem_mem h))
      dsimp at this
      omega
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt h)]
      simp
  have hpos : y.size ≤ x.length + 1 := by omega
  change (dates.getD j 0 + y).size ≤ x.length + 2
  apply Nat.size_le.mpr
  rw [pow_succ]
  have := Nat.size_le.mp hdate
  have := Nat.size_le.mp hpos
  omega

private theorem entryBound {f g : Job i → ℕ} (h : valid i (certificate i f g))
    (N : ℕ) (hn : i.1.2.1.length ≤ N) (hm : i.1.1.size ≤ N)
    (j : Job i) (hd : (i.2.2.1.getD j 0 + i.2.2.2.1).size ≤ N) :
    (bitEncode (entry i f g j)).length ≤ 8 * N + 4 + N * (2 * N + 1) := by
  classical
  have hr := row_certificate f g j
  obtain ⟨ho, -, -, hlt⟩ := h.2.1 j (h.1.mem j)
  rw [List.getD_eq_getElem _ _ j.isLt, hr] at ho
  rw [hr] at hlt
  have hj := h.1.2.2.2.2.2.1 _ (List.getElem_mem j.isLt)
  have he := List.getElem_mem (l := i.1.2.1[j.val]) (n := 0) (by rw [hj]; decide)
  have hf : (f j).size ≤ N :=
    (Nat.size_le_size (Nat.le_of_not_gt ((ho _ he).2.2 _ (ho _ he).2.1).2)).trans hm
  have hs : (g j + i.2.2.2.2).size ≤ N := (Nat.size_le_size (Nat.le_of_lt hlt)).trans hd
  have hg := (Nat.size_le_size (Nat.le_add_right (g j) i.2.2.2.2)).trans hs
  have hl : (bitEncode (descendants i j)).length ≤ N * (2 * N + 1) := by
    apply bounded_nat_list_encode_length_le
    · unfold descendants
      rw [List.length_map]
      exact (List.length_filter_le _ _).trans (by simpa using hn)
    · intro a ha
      obtain ⟨k, -, rfl⟩ := List.mem_map.mp ha
      exact k.isLt.trans_le hn
  change (delimit (bitEncode (f j)) ++ (delimit (bitEncode (g j)) ++
    (delimit (bitEncode (g j + i.2.2.2.2)) ++ (delimit (bitEncode (i.2.2.1.getD j 0 +
      i.2.2.2.1)) ++ bitEncode (descendants i j))))).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  omega

private theorem rowsBound (rs : List Row) (B : ℕ) (h : ∀ r ∈ rs, (bitEncode r).length ≤ B) :
    (bitEncode rs).length ≤ rs.length * (2 * B + 1) := by
  induction rs with
  | nil => exact Nat.zero_le _
  | cons r rs ih =>
    have ht := ih fun a ha => h a (List.mem_cons_of_mem _ ha)
    have hr := h r List.mem_cons_self
    change (delimit (bitEncode r) ++ bitEncode rs).length ≤ _
    rw [List.length_append, length_delimit, List.length_cons, Nat.succ_mul rs.length]
    omega

private theorem certificateBound {x : Word} (hx : bitDecode x = some i) {f g : Job i → ℕ}
    (h : valid i (certificate i f g)) :
    (bitEncode (certificate i f g)).length ≤ 50 * (x.length + 2) ^ 3 := by
  let N := x.length + 2
  obtain ⟨hn, hm, hd⟩ := inputBounds hx
  have hsize : i.1.2.1.length.size ≤ N := Nat.size_le.mpr (hn.trans_lt Nat.lt_two_pow_self)
  have hidx := bounded_nat_list_encode_length_le (List.range i.1.2.1.length) N
    (by simpa using hn) (fun _ ha => (List.mem_range.mp ha).trans_le hn)
  have hrs := rowsBound (List.ofFn (entry i f g)) (8 * N + 4 + N * (2 * N + 1)) (by
    intro r hr
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
    exact entryBound h N hn hm j (hd j))
  rw [List.length_ofFn] at hrs
  have hr := hrs.trans (Nat.mul_le_mul_right _ hn)
  change (delimit (bitEncode i.1.2.1.length) ++ (delimit (bitEncode (List.range i.1.2.1.length)) ++
    bitEncode (List.ofFn (entry i f g)))).length ≤ 50 * N ^ 3
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  have hp : 1 ≤ N := by unfold N; omega
  have h₂ : N ≤ N * N := Nat.le_mul_of_pos_right _ hp
  have h₃ : N * N ≤ N * N * N := Nat.le_mul_of_pos_right _ hp
  change _ ≤ N * (2 * (8 * N + 4 + N * (2 * N + 1)) + 1) at hr
  linarith only [hp, h₂, h₃, hsize, hidx, hr]

/-! ### The verifier on bit strings -/

private theorem verifier : ∃ V : Word × Word → Bool, IsPolyTime V ∧
    ∀ x y, V (x, y) = true ↔ ∃ i : Inst, ∃ w : Cert,
      bitDecode x = some i ∧ bitDecode y = some w ∧ valid i w := by
  obtain ⟨r, hr, spec⟩ := checksValid
  let check (s : Word) := (bitDecode (α := Inst × Cert) s).isSome && r s
  have dec : PolyDecodable (Inst × Cert) := by
    repeat' first | apply polyDecodable_nat | apply polyDecodable_prod | apply polyDecodable_list
  have raw : IsPolyTime check :=
    IsPolyTime.combine Bool.and (dec id ⟨Turing.idComputableInPolyTime bitEncode⟩) hr
  refine ⟨fun z => check (delimit z.1 ++ z.2), ?_, fun x y => ?_⟩
  · have unpack : IsPolyTime unframeBits := polyBlocks _ _ _
    have h := polyPack (polyFirstFrame.comp unpack) (polyAfterFrame.comp unpack)
    refine polyFromRaw (h.comp raw) ?_
    rintro ⟨x, y⟩
    change check (delimit (unframeBits (firstFrame (delimit (bitEncode x) ++ bitEncode y))) ++
      unframeBits (afterFrame (delimit (bitEncode x) ++ bitEncode y))) = _
    simp [unframeBits_encode]
  · simp only [check, Bool.and_eq_true, Option.isSome_iff_exists]
    constructor
    · rintro ⟨⟨⟨i, w⟩, h⟩, hv⟩
      obtain ⟨hi, hw⟩ := decode_pair_fields h
      rw [firstFrame_delimit] at hi
      rw [afterFrame_delimit] at hw
      exact ⟨i, w, hi, hw, (spec _ _ h).mp hv⟩
    · rintro ⟨i, w, hi, hw, hv⟩
      have h := decodePack hi hw
      exact ⟨⟨_, h⟩, (spec _ _ h).mpr hv⟩

/-- **`PMPM|outtree; pᵢ = 1|L_max` belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem multipurposeParallelOutTreeMaxLateness_mem_NP :
    multipurposeParallelOutTreeMaxLatenessDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨V, hV, spec⟩ := verifier
  refine ⟨Polynomial.C 50 * (Polynomial.X + 2) ^ 3, V, hV, fun x => ?_⟩
  cases hx : bitDecode (α := Inst) x with
  | none => simp [multipurposeParallelOutTreeMaxLatenessDec, hx, spec]
  | some i =>
    simp only [multipurposeParallelOutTreeMaxLatenessDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨f, g, h⟩ := complete hw hf
      refine ⟨bitEncode (certificate i f g), ?_,
        (spec _ _).mpr ⟨i, _, hx, bitDecode_bitEncode _, h⟩⟩
      simpa using certificateBound hx h
    · rintro ⟨y, -, hy⟩
      obtain ⟨j, w, hj, -, h⟩ := (spec _ _).mp hy
      cases Option.some.inj (hj.symm.trans hx)
      exact h.sound

end MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelOutTreeMaxLateness

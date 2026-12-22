/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.DirectedTwoCommodityIntegralFlowCommonTerminalsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import Mathlib.Data.List.Forall2

/-!
# Two integral flows with common terminals: membership in NP

The vertex count is binary. The verifier visits only listed endpoints and the sink,
not the whole vertex range. The certificate gives the two flows and their sum on each
arc. It also supplies a table of sums: for each balance check, two rows list the
contributions in arc order and give their totals. The same mechanism counts occurrences
of an endpoint pair, to rule out duplicate arcs and duplicate restrictions.

The frame loops compare each row with the data that determined it, then the SUBSET-SUM
verifier checks its total with all entries selected. Raw binary payloads are normalized
before passing them to SUBSET-SUM, not assumed canonical.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DirectedTwoCommodityIntegralFlowCommonTerminals

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode)
open Cslib.Complexity.Karp (encodeSS isPolyTime_ssCheck)
open Cslib.Complexity.Karp.SSVerify (ssCheck pick ssCheck_encode)
open DirectedTwoCommodityIntegralFlow (arcs capacity CommodityFlow)

/-! ### Reasoning about arbitrary decoded inputs to the frame loops -/

private abbrev Bits := List Bool

private theorem rawId : IsPolyTime (fun s : Bits => s) :=
  ⟨Turing.idComputableInPolyTime bitEncode⟩

section
variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

private def Reads (f : α → β) : Prop :=
  ∃ r : Bits → Bits, IsPolyTime r ∧ ∀ s a, bitDecode s = some a → bitDecode (r s) = some (f a)

private def Checks (P : α → Prop) : Prop :=
  ∃ r : Bits → Bool, IsPolyTime r ∧ ∀ s a, bitDecode s = some a → (r s = true ↔ P a)

private theorem input (α : Type) [BitstringEncoding α] : Reads (fun a : α => a) :=
  ⟨_, rawId, fun _ _ h => h⟩

private theorem fixed (n : β) : Reads (fun _ : α => n) :=
  ⟨_, polyConst (bitEncode n), fun _ _ _ => bitDecode_bitEncode n⟩

private theorem Reads.fst {f : α → β × γ} (h : Reads f) : Reads (fun a => (f a).1) := by
  obtain ⟨r, hr, he⟩ := h
  exact ⟨_, hr.comp polyFirstFrame, fun s a ha => (decode_pair_fields (he s a ha)).1⟩

private theorem Reads.snd {f : α → β × γ} (h : Reads f) : Reads (fun a => (f a).2) := by
  obtain ⟨r, hr, he⟩ := h
  exact ⟨_, hr.comp polyAfterFrame, fun s a ha => (decode_pair_fields (he s a ha)).2⟩

private theorem packed {s t : Bits} {a : α} {b : β} (hs : bitDecode s = some a)
    (ht : bitDecode t = some b) : bitDecode (delimit s ++ t) = some (a, b) := by
  simp [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit, hs, ht]

private theorem Checks.and {P Q : α → Prop} (h : Checks P) (k : Checks Q) :
    Checks (fun a => P a ∧ Q a) := by
  obtain ⟨_, hr, he⟩ := h
  obtain ⟨_, ht, hd⟩ := k
  exact ⟨_, combine Bool.and hr ht, fun s a ha => by simp [he s a ha, hd s a ha]⟩

private theorem Checks.or {P Q : α → Prop} (h : Checks P) (k : Checks Q) :
    Checks (fun a => P a ∨ Q a) := by
  obtain ⟨_, hr, he⟩ := h
  obtain ⟨_, ht, hd⟩ := k
  exact ⟨_, combine Bool.or hr ht, fun s a ha => by simp [he s a ha, hd s a ha]⟩

private theorem Checks.not {P : α → Prop} (h : Checks P) : Checks (fun a => ¬P a) := by
  obtain ⟨_, hr, he⟩ := h
  refine ⟨_, polyNotB hr, fun s a ha => ?_⟩
  simp [← he s a ha]

private theorem Checks.imp {P Q : α → Prop} (h : Checks P) (k : Checks Q) :
    Checks (fun a => P a → Q a) := by
  simpa only [imp_iff_not_or] using h.not.or k

private theorem Reads.eq {f g : α → ℕ} (h : Reads f) (k : Reads g) :
    Checks (fun a => f a = g a) := by
  obtain ⟨_, hr, he⟩ := h
  obtain ⟨_, ht, hd⟩ := k
  refine ⟨_, polyNatEq hr ht, fun s a ha => ?_⟩
  rw [decide_eq_true_eq, Option.some.inj (he s a ha), Option.some.inj (hd s a ha)]

private theorem Reads.lt {f g : α → ℕ} (h : Reads f) (k : Reads g) :
    Checks (fun a => f a < g a) := by
  obtain ⟨_, hr, he⟩ := h
  obtain ⟨_, ht, hd⟩ := k
  refine ⟨_, polyNatLt hr ht, fun s a ha => ?_⟩
  rw [decide_eq_true_eq, Option.some.inj (he s a ha), Option.some.inj (hd s a ha)]

private theorem Reads.le {f g : α → ℕ} (h : Reads f) (k : Reads g) :
    Checks (fun a => f a ≤ g a) := by simpa only [not_lt] using (k.lt h).not

private theorem Checks.branch {P : α → Prop} [∀ a, Decidable (P a)] (h : Checks P)
    {f g : α → β} (hf : Reads f) (hg : Reads g) : Reads (fun a => if P a then f a else g a) := by
  obtain ⟨_, hr, he⟩ := h
  obtain ⟨_, ht, hd⟩ := hf
  obtain ⟨_, hu, hc⟩ := hg
  refine ⟨_, polyIte hr ht hu, fun s a ha => ?_⟩
  by_cases hp : P a <;> simp [he s a ha, hp, hd s a ha, hc s a ha]

private theorem Reads.every {l : α → List β} (h : Reads l) {P : α → β → Prop}
    (k : Checks fun p : α × β => P p.1 p.2) : Checks (fun a => ∀ b ∈ l a, P a b) := by
  classical
  obtain ⟨_, hl, el⟩ := h
  obtain ⟨r, hr, er⟩ := k
  let test := fun s t => r (delimit s ++ t)
  refine ⟨_, polyAllF (P := test) ((polyPack polyFirstFrame polyAfterFrame).comp hr)
    rawId hl, fun s a ha => ?_⟩
  rw [allF_decode (Q := fun b => decide (P a b)) (el s a ha) (fun t b hb => ?_)]
  · simp
  · rw [Bool.eq_iff_iff, decide_eq_true_eq]; exact er _ _ (packed ha hb)

private theorem Reads.someMem {l : α → List β} (h : Reads l) {P : α → β → Prop}
    (k : Checks fun p : α × β => P p.1 p.2) : Checks (fun a => ∃ b ∈ l a, P a b) := by
  classical
  obtain ⟨_, hl, el⟩ := h
  obtain ⟨r, hr, er⟩ := k
  let test := fun s t => r (delimit s ++ t)
  refine ⟨_, polyAnyF (P := test) ((polyPack polyFirstFrame polyAfterFrame).comp hr)
    rawId hl, fun s a ha => ?_⟩
  rw [anyF_decode (Q := fun b => decide (P a b)) (el s a ha) (fun t b hb => ?_)]
  · simp
  · rw [Bool.eq_iff_iff, decide_eq_true_eq]; exact er _ _ (packed ha hb)

private theorem Reads.mapEq {l : α → List β} {m : α → List γ} (h : Reads l) (k : Reads m)
    {f : α → β → γ} (q : Checks fun p : α × β × γ => f p.1 p.2.1 = p.2.2) :
    Checks (fun a => (l a).map (f a) = m a) := by
  classical
  obtain ⟨_, hl, el⟩ := h
  obtain ⟨_, hm, em⟩ := k
  obtain ⟨r, hr, er⟩ := q
  let test := fun s t u => r (delimit s ++ (delimit t ++ u))
  have hp := polyPack polyFirstFrame (polyPack (polyAfterFrame.comp polyFirstFrame)
    (polyAfterFrame.comp polyAfterFrame))
  refine ⟨_, polyAll2 (P := test) (hp.comp hr) rawId hl hm, fun s a ha => ?_⟩
  rw [all2_decode (Q := fun b c => decide (f a b = c)) (el s a ha) (em s a ha)
    (fun t u b c hb hc => ?_)]
  · change _ ↔ (l a).map (f a) = m a
    rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_iff_zip]
    simp [Prod.forall]
  · rw [Bool.eq_iff_iff, decide_eq_true_eq]; exact er _ _ (packed ha (packed hb hc))

end

/-! ### Binary sums, including on noncanonical payloads -/

private def canonical : Bits → Bits :=
  blocks [] (fun b => [true, b]) (fun last =>
    if last = some false then delimit [true] else delimit [])

private theorem canonical_frames (ps : List Bits) :
    canonical (ps.map delimit).flatten = ((ps.map decodeNat).flatMap fun n =>
      delimit (encodeNat n)) := by
  induction ps with
  | nil => simp [canonical]
  | cons p ps ih =>
    rw [List.map_cons, List.flatten_cons, canonical, blocks_frame, ← canonical, ih,
      List.nil_append, List.map_cons, List.flatMap_cons, ← normalizeNat_eq_encode_decode]
    congr 1
    unfold normalizeNat
    split
    · exact (FrameMap.delimit_append _ _).symm
    · simpa using (FrameMap.delimit_append p []).symm

private theorem select_all (ns : List ℕ) :
    pick ns (List.replicate ns.length true) = ns := by
  induction ns <;> simp_all [pick, List.replicate_succ]

section
variable {α : Type} [BitstringEncoding α]

private theorem Reads.cons {f : α → ℕ} {l : α → List ℕ} (hf : Reads f) (hl : Reads l) :
    Reads (fun a => f a :: l a) := by
  obtain ⟨r, hr, er⟩ := hf
  obtain ⟨t, ht, et⟩ := hl
  refine ⟨_, polyPack hr ht, fun s a ha => ?_⟩
  have hd := et s a ha
  rw [decode_list_nat] at hd ⊢
  obtain ⟨ps, hp, he⟩ := Option.map_eq_some_iff.mp hd
  rw [blocks_decode_sound hp]
  change (undelimitBlocks (((r s :: ps).map delimit).flatten)).map (List.map decodeNat) = _
  rw [undelimitBlocks_flatten_delimit, Option.map_some, List.map_cons, he,
    Option.some.inj (er s a ha)]

private theorem Reads.sum {l : α → List ℕ} {t : α → ℕ} (hl : Reads l) (ht : Reads t) :
    Checks (fun a => (l a).sum = t a) := by
  obtain ⟨r, hr, er⟩ := hl
  obtain ⟨u, hu, eu⟩ := ht
  have hc : IsPolyTime canonical := polyBlocks _ _ _
  have hm : IsPolyTime (marks [true]) := polyBlocks _ _ _
  have h := polyPack (hu.comp Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat)
    (hr.comp hc)
  refine ⟨_, (polyPair h (hr.comp hm)).comp isPolyTime_ssCheck, fun s a ha => ?_⟩
  have hd := er s a ha
  rw [decode_list_nat] at hd
  obtain ⟨ps, hp, he⟩ := Option.map_eq_some_iff.mp hd
  change ssCheck (delimit (normalizeNat (u s)) ++ canonical (r s)) (marks [true] (r s)) =
    true ↔ (l a).sum = t a
  rw [blocks_decode_sound hp, canonical_frames, marks_frames, normalizeNat_eq_encode_decode,
    Option.some.inj (eu s a ha), ← he, ← encodeSS, ssCheck_encode]
  have hm' : (List.replicate ps.length [true]).flatten =
      List.replicate (ps.map decodeNat).length true := by
    simp only [List.length_map]
    induction ps.length <;> simp_all only [List.replicate_succ, List.flatten_cons,
      List.cons_append, List.nil_append, List.replicate_zero, List.flatten_nil]
  rw [hm', select_all]

private theorem Reads.add {f g t : α → ℕ} (hf : Reads f) (hg : Reads g) (ht : Reads t) :
    Checks (fun a => f a + g a = t a) := by
  simpa using (hf.cons (hg.cons (fixed []))).sum ht

end

/-! ### The certificate and the checks on decoded data -/

private abbrev Instance := DirectedTwoCommodityIntegralFlowCommonTerminalsInstance
private abbrev Triple := ℕ × ℕ × ℕ
private abbrev Entry := Triple × Triple
private abbrev Row := List ℕ × ℕ
private abbrev Table := List Row
private abbrev Cert := List Entry × Table

private def key (a : Triple) := (a.1, a.2.1)
private def mark (a b : Triple) := if key a = key b then 1 else 0

private def distinct (L : List Triple) (T : Table) : Prop :=
  ∀ a ∈ L, ∃ w ∈ T, L.map (mark a) = w.1 ∧ w.1.sum = 1

private def terminals (n : ℕ) (st : Triple) : Prop :=
  st.1 < n ∧ st.2.1 < n ∧ 0 < st.2.2

private def valid (i : Instance) (T : Table) : Prop :=
  distinct i.1.2.1 T ∧
  (∀ a ∈ i.1.2.1, a.1 < i.1.1 ∧ a.2.1 < i.1.1 ∧ a.1 ≠ a.2.1 ∧ 0 < a.2.2) ∧
  terminals i.1.1 i.1.2.2.1 ∧ terminals i.1.1 i.1.2.2.2 ∧
  i.1.2.2.1.1 = i.1.2.2.2.1 ∧ i.1.2.2.1.2.1 = i.1.2.2.2.2.1 ∧
  distinct i.2 T ∧
  ∀ r ∈ i.2, (∃ a ∈ i.1.2.1, key a = key r) ∧ (r.2.2 = 1 ∨ r.2.2 = 2)

private def incoming (f : Entry → ℕ) (v : ℕ) (e : Entry) := if e.1.2.1 = v then f e else 0
private def outgoing (f : Entry → ℕ) (v : ℕ) (e : Entry) := if e.1.1 = v then f e else 0

-- With zero demand we test equality, and at the sink we test the lower bound.
private def balance (E : List Entry) (T : Table) (f : Entry → ℕ) (v d : ℕ) : Prop :=
  ∃ a ∈ T, E.map (incoming f v) = a.1 ∧ a.1.sum = a.2 ∧
  ∃ b ∈ T, E.map (outgoing f v) = b.1 ∧ d + b.1.sum = b.2 ∧
    b.2 ≤ a.2 ∧ (d = 0 → a.2 = b.2)

private def atVertex (E : List Entry) (T : Table) (f : Entry → ℕ) (st : Triple) (v : ℕ) : Prop :=
  v ≠ st.1 → v ≠ st.2.1 → balance E T f v 0

private def routed (E : List Entry) (T : Table) (f : Entry → ℕ) (st : Triple) : Prop :=
  balance E T f st.2.1 st.2.2 ∧
    ∀ e ∈ E, atVertex E T f st e.1.1 ∧ atVertex E T f st e.1.2.1

private def flow₁ (e : Entry) := e.2.1
private def flow₂ (e : Entry) := e.2.2.1

private def check (i : Instance) (c : Cert) : Prop :=
  valid i c.2 ∧ c.1.map Prod.fst = i.1.2.1 ∧
  (∀ e ∈ c.1, flow₁ e + flow₂ e = e.2.2.2 ∧ e.2.2.2 ≤ e.1.2.2) ∧
  routed c.1 c.2 flow₁ i.1.2.2.1 ∧ routed c.1 c.2 flow₂ i.1.2.2.2 ∧
  ∀ r ∈ i.2, ∀ e ∈ c.1, key e.1 = key r →
    (r.2.2 = 1 → flow₂ e = 0) ∧ (r.2.2 = 2 → flow₁ e = 0)

/-! ### Polynomial time of the checks -/

section
variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

private theorem Reads.comp {f : α → β} {g : β → γ} (h : Reads f) (k : Reads g) :
    Reads (fun a => g (f a)) := by
  obtain ⟨_, hr, er⟩ := h
  obtain ⟨_, ht, et⟩ := k
  exact ⟨_, hr.comp ht, fun s a ha => et _ _ (er s a ha)⟩

private theorem Reads.up {f : α → β} (h : Reads f) (γ : Type) [BitstringEncoding γ] :
    Reads (fun p : α × γ => f p.1) := (input _).fst.comp h

private theorem Reads.same {a b : α → Triple} (ha : Reads a) (hb : Reads b) :
    Checks (fun x => key (a x) = key (b x)) := by
  simp only [key, Prod.mk.injEq]
  exact (ha.fst.eq hb.fst).and (ha.snd.fst.eq hb.snd.fst)

private theorem Reads.tripleEq {a b : α → Triple} (ha : Reads a) (hb : Reads b) :
    Checks (fun x => a x = b x) := by
  simp only [Prod.ext_iff]
  exact (ha.fst.eq hb.fst).and ((ha.snd.fst.eq hb.snd.fst).and (ha.snd.snd.eq hb.snd.snd))

private theorem polyDistinct {l : α → List Triple} {t : α → Table} (hl : Reads l) (ht : Reads t) :
    Checks (fun x => distinct (l x) (t x)) := by
  unfold distinct
  refine hl.every ((ht.up Triple).someMem ?_)
  have r := (input ((α × Triple) × Row)).snd
  refine Checks.and (((hl.up Triple).up Row).mapEq r.fst ?_) (r.fst.sum (fixed 1))
  have p := input (((α × Triple) × Row) × Triple × ℕ)
  exact ((p.fst.fst.snd.same p.snd.fst).branch (fixed 1) (fixed 0)).eq p.snd.snd

private theorem polyTerminals {n : α → ℕ} {st : α → Triple} (hn : Reads n) (hs : Reads st) :
    Checks (fun x => terminals (n x) (st x)) :=
  (hs.fst.lt hn).and ((hs.snd.fst.lt hn).and ((fixed 0).lt hs.snd.snd))

private theorem polyValid {i : α → Instance} {t : α → Table} (h : Reads i) (ht : Reads t) :
    Checks (fun x => valid (i x) (t x)) := by
  have n := h.fst.fst
  have l := h.fst.snd.fst
  have s := h.fst.snd.snd.fst
  have u := h.fst.snd.snd.snd
  have a := (input (α × Triple)).snd
  unfold valid
  refine (polyDistinct l ht).and (Checks.and (l.every ?_) ((polyTerminals n s).and
    ((polyTerminals n u).and ((s.fst.eq u.fst).and ((s.snd.fst.eq u.snd.fst).and
    ((polyDistinct h.snd ht).and (h.snd.every ?_)))))))
  · exact (a.fst.lt (n.up Triple)).and ((a.snd.fst.lt (n.up Triple)).and
      ((a.fst.eq a.snd.fst).not.and ((fixed 0).lt a.snd.snd)))
  · have p := input ((α × Triple) × Triple)
    exact ((l.up Triple).someMem (p.snd.same p.fst.snd)).and
      ((a.snd.snd.eq (fixed 1)).or (a.snd.snd.eq (fixed 2)))

private theorem polyBalance {E : α → List Entry} {T : α → Table} {f : Entry → ℕ}
    {v d : α → ℕ} (hE : Reads E) (hT : Reads T) (hf : Reads f) (hv : Reads v) (hd : Reads d) :
    Checks (fun x => balance (E x) (T x) f (v x) (d x)) := by
  unfold balance
  have a := (input (α × Row)).snd
  have b := (input ((α × Row) × Row)).snd
  have k := (hd.up Row).up Row
  refine hT.someMem (Checks.and ((hE.up Row).mapEq a.fst ?_) ((a.fst.sum a.snd).and
    ((hT.up Row).someMem (Checks.and (((hE.up Row).up Row).mapEq b.fst ?_)
    (Checks.and ?_ ((b.snd.le (a.up Row).snd).and
      ((k.eq (fixed 0)).imp ((a.up Row).snd.eq b.snd))))))))
  · have p := input ((α × Row) × Entry × ℕ)
    exact ((p.snd.fst.fst.snd.fst.eq (p.fst.fst.comp hv)).branch (p.snd.fst.comp hf)
      (fixed 0)).eq p.snd.snd
  · have p := input (((α × Row) × Row) × Entry × ℕ)
    exact ((p.snd.fst.fst.fst.eq (p.fst.fst.fst.comp hv)).branch (p.snd.fst.comp hf)
      (fixed 0)).eq p.snd.snd
  · simpa only [List.sum_cons] using (k.cons b.fst).sum b.snd

private theorem polyAt {E : α → List Entry} {T : α → Table} {f : Entry → ℕ}
    {st : α → Triple} {v : α → ℕ} (hE : Reads E) (hT : Reads T) (hf : Reads f)
    (hs : Reads st) (hv : Reads v) : Checks (fun x => atVertex (E x) (T x) f (st x) (v x)) :=
  (hv.eq hs.fst).not.imp ((hv.eq hs.snd.fst).not.imp (polyBalance hE hT hf hv (fixed 0)))

private theorem polyRouted {E : α → List Entry} {T : α → Table} {f : Entry → ℕ}
    {st : α → Triple} (hE : Reads E) (hT : Reads T) (hf : Reads f) (hs : Reads st) :
    Checks (fun x => routed (E x) (T x) f (st x)) := by
  have e := (input (α × Entry)).snd.fst
  unfold routed
  refine (polyBalance hE hT hf hs.snd.fst hs.snd.snd).and (hE.every ?_)
  exact (polyAt (hE.up Entry) (hT.up Entry) hf (hs.up Entry) e.fst).and
    (polyAt (hE.up Entry) (hT.up Entry) hf (hs.up Entry) e.snd.fst)

end

private theorem polyCheck : Checks (fun p : Instance × Cert => check p.1 p.2) := by
  have i := (input (Instance × Cert)).fst
  have c := (input (Instance × Cert)).snd
  have f : Reads flow₁ := (input Entry).snd.fst
  have g : Reads flow₂ := (input Entry).snd.snd.fst
  unfold check
  refine (polyValid i c.snd).and (Checks.and (c.fst.mapEq i.fst.snd.fst ?_)
    (Checks.and (c.fst.every ?_) ((polyRouted c.fst c.snd f i.fst.snd.snd.fst).and
    ((polyRouted c.fst c.snd g i.fst.snd.snd.snd).and
    (i.snd.every ((c.fst.up Triple).every ?_))))))
  · have p := input ((Instance × Cert) × Entry × Triple)
    exact p.snd.fst.fst.tripleEq p.snd.snd
  · have e := (input ((Instance × Cert) × Entry)).snd
    exact ((e.comp f).add (e.comp g) e.snd.snd.snd).and (e.snd.snd.snd.le e.fst.snd.snd)
  · have p := input (((Instance × Cert) × Triple) × Entry)
    have k := p.fst.snd.snd.snd
    exact (p.snd.fst.same p.fst.snd).imp (((k.eq (fixed 1)).imp ((p.snd.comp g).eq
      (fixed 0))).and ((k.eq (fixed 2)).imp ((p.snd.comp f).eq (fixed 0))))

private theorem verifier : ∃ V : Bits × Bits → Bool, IsPolyTime V ∧ ∀ x w, V (x, w) = true ↔
    ∃ i c, bitDecode x = some i ∧ bitDecode w = some c ∧ check i c := by
  obtain ⟨r, hr, er⟩ := polyCheck
  have n := polyDecodable_nat
  have t := polyDecodable_prod n (polyDecodable_prod n n)
  have i : PolyDecodable Instance := polyDecodable_prod (polyDecodable_prod n
    (polyDecodable_prod (polyDecodable_list t) (polyDecodable_prod t t))) (polyDecodable_list t)
  have c : PolyDecodable Cert := polyDecodable_prod (polyDecodable_list (polyDecodable_prod t t))
    (polyDecodable_list (polyDecodable_prod (polyDecodable_list n) n))
  have u : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := polyFirstFrame.comp u
  have w := polyAfterFrame.comp u
  let V (p : Bits × Bits) := (bitDecode (α := Instance) p.1).isSome &&
    (bitDecode (α := Cert) p.2).isSome && r (delimit p.1 ++ p.2)
  refine ⟨V, polyFromRaw (combine Bool.and (combine Bool.and (i _ x) (c _ w))
    ((polyPack x w).comp hr)) ?_, ?_⟩
  · rintro ⟨a, b⟩
    have he : bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl
    simp only [V, he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
      unframeBits_encode]
  · intro a b
    cases ha : bitDecode (α := Instance) a with
    | none => simp [V, ha]
    | some j =>
      cases hb : bitDecode (α := Cert) b with
      | none => simp [V, hb]
      | some d => simp [V, ha, hb, er _ _ (packed ha hb)]

/-! ### From the sparse certificate to flows on all vertex pairs -/

private theorem count_mark (a : Triple) (L : List Triple) :
    (L.map (mark a)).sum = (L.map key).count (key a) := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    by_cases h : key a = key b <;> simp [mark, ih, h, Ne.symm, Nat.add_comm]

private theorem distinct_sound {L : List Triple} {T : Table} (h : distinct L T) :
    (L.map key).Nodup := by
  rw [List.nodup_iff_count_eq_one]
  intro k hk
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hk
  obtain ⟨w, _, he, hs⟩ := h a ha
  rw [← count_mark, he, hs]

-- Split off the two multiplicity checks from the remaining well-formedness conditions.
private theorem valid_iff (i : Instance) (T : Table) :
    valid i T ↔ WellFormed i ∧ distinct i.1.2.1 T ∧ distinct i.2 T := by
  have hn := @distinct_sound i.1.2.1 T
  have hr := @distinct_sound i.2 T
  simp only [valid, WellFormed, DirectedTwoCommodityIntegralFlow.WellFormed, arcs,
    terminals, List.forall_mem_map, key] at *
  simp only [List.mem_map]
  constructor
  · rintro ⟨h, ha, hs, ht, hu, hv, k, hl⟩
    exact ⟨⟨⟨⟨hn h, fun a he => ⟨(ha a he).1, (ha a he).2.1, (ha a he).2.2.1⟩⟩,
      fun a he => (ha a he).2.2.2, hs, ht⟩, hu, hv, hr k, hl⟩, h, k⟩
  · rintro ⟨⟨⟨⟨_, ha⟩, hp, hs, ht⟩, hu, hv, _, hl⟩, h, k⟩
    exact ⟨h, fun a he => ⟨(ha a he).1, (ha a he).2.1, (ha a he).2.2, hp a he⟩,
      hs, ht, hu, hv, k, hl⟩

private theorem cap_on {i : Instance} (hw : WellFormed i) {a : Triple} (ha : a ∈ i.1.2.1) :
    capacity i.1 a.1 a.2.1 = a.2.2 := by
  unfold capacity
  cases h : i.1.2.1.find? (fun b => decide (b.1 = a.1 ∧ b.2.1 = a.2.1)) with
  | none => exact absurd (List.find?_eq_none.mp h a ha) (by simp)
  | some b =>
    have he : key b = key a := by simpa [key] using List.find?_some h
    have hn : (i.1.2.1.map key).Nodup := hw.1.1.1
    rw [List.inj_on_of_nodup_map hn (List.mem_of_find?_eq_some h) ha he]
    rfl

private theorem cap_off {i : Instance} {u v : ℕ} (h : (u, v) ∉ arcs i.1) :
    capacity i.1 u v = 0 := by
  have hn : (i.1.2.1.find? fun a => decide (a.1 = u ∧ a.2.1 = v)) = none := by
    apply List.find?_eq_none.mpr
    intro a ha
    simp only [decide_eq_true_eq]
    exact fun he => h (List.mem_map.mpr ⟨a, ha, Prod.ext he.1 he.2⟩)
  rw [capacity, hn]; rfl

private def sparse (E : List Entry) (f : Entry → ℕ) (u v : ℕ) : ℕ :=
  (E.map fun e => if key e.1 = (u, v) then f e else 0).sum

private theorem sparse_off {i : Instance} {E : List Entry} (hE : E.map Prod.fst = i.1.2.1)
    {u v : ℕ} (h : (u, v) ∉ arcs i.1) (f : Entry → ℕ) : sparse E f u v = 0 := by
  apply List.sum_eq_zero
  intro n hn
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hn
  exact ite_eq_right fun hk => h (List.mem_map.mpr ⟨e.1, hE ▸ List.mem_map_of_mem he, hk⟩)

private theorem sparse_on {i : Instance} {E : List Entry} (hw : WellFormed i)
    (hE : E.map Prod.fst = i.1.2.1) {e : Entry} (he : e ∈ E) (f : Entry → ℕ) :
    sparse E f e.1.1 e.1.2.1 = f e := by
  have nd : (E.map fun b => key b.1).Nodup := by
    change (E.map (key ∘ Prod.fst)).Nodup
    rw [← List.map_map, hE]
    exact hw.1.1.1
  unfold sparse
  rw [List.sum_map_eq_nsmul_single e _ _, List.count_eq_one_of_mem (nd.of_map _) he,
    one_smul]
  · simp [key]
  intro b hb hm
  exact ite_eq_right fun hk => hb (List.inj_on_of_nodup_map nd hm he hk)

private def bounded (E : List Entry) (n : ℕ) := ∀ e ∈ E, e.1.1 < n ∧ e.1.2.1 < n

private theorem bounds {i : Instance} {E : List Entry} (hw : WellFormed i)
    (hE : E.map Prod.fst = i.1.2.1) : bounded E i.1.1 := by
  intro e he
  have hm : e.1 ∈ i.1.2.1 := hE ▸ List.mem_map_of_mem he
  have h := hw.1.1.2 (key e.1) (List.mem_map_of_mem hm)
  exact ⟨h.1, h.2.1⟩

-- The two dense sums reduce to sums in list order. In particular, a vertex omitted
-- by the verifier has both sums zero.
private theorem totals {E : List Entry} {n : ℕ} (hb : bounded E n) (f : Entry → ℕ) (v : Fin n) :
    (∑ u : Fin n, sparse E f u v) = (E.map (incoming f v)).sum ∧
    (∑ u : Fin n, sparse E f v u) = (E.map (outgoing f v)).sum := by
  induction E with
  | nil => simp [sparse]
  | cons e E ih =>
    obtain ⟨hu, hw⟩ := hb e (by simp)
    obtain ⟨hi, ho⟩ := ih fun b hm => hb b (List.mem_cons_of_mem _ hm)
    have hc (u w : ℕ) : sparse (e :: E) f u w =
        (if key e.1 = (u, w) then f e else 0) + sparse E f u w := by simp [sparse]
    have aux (k : ℕ) (hk : k < n) : (∑ u : Fin n, if k = u.val then f e else 0) = f e := by
      simpa only [Fin.ext_iff] using (Finset.sum_ite_eq Finset.univ (⟨k, hk⟩ : Fin n)
        (fun _ => f e)).trans (ite_eq_left (Finset.mem_univ _))
    simp only [hc, Finset.sum_add_distrib, hi, ho, List.map_cons, List.sum_cons,
      Nat.add_right_cancel_iff, key, Prod.mk.injEq]
    constructor
    · by_cases h : e.1.2.1 = v.val <;> simp [h, incoming, aux _ hu]
    · by_cases h : e.1.1 = v.val <;> simp [h, outgoing, aux _ hw]

private def satisfies (E : List Entry) (f : Entry → ℕ) (v d : ℕ) : Prop :=
  d + (E.map (outgoing f v)).sum ≤ (E.map (incoming f v)).sum ∧
    (d = 0 → (E.map (incoming f v)).sum = (E.map (outgoing f v)).sum)

private theorem balance_sound {E : List Entry} {T : Table} {f : Entry → ℕ} {v d : ℕ}
    (h : balance E T f v d) : satisfies E f v d := by
  obtain ⟨a, _, ha, hs, b, _, hb, ht, hl, he⟩ := h
  unfold satisfies
  rw [ha, hb, hs, ht]
  exact ⟨hl, fun hd => by simpa [hd] using (he hd).trans ht.symm⟩

private theorem routed_sound {i : Instance} {E : List Entry} {T : Table} {f : Entry → ℕ}
    {st : Triple} (hb : bounded E i.1.1) (hst : terminals i.1.1 st)
    (hc : ∀ u v : Fin i.1.1, sparse E f u v ≤ capacity i.1 u v) (hr : routed E T f st) :
    CommodityFlow i.1 st (fun u v => sparse E f u v) := by
  refine ⟨hst.1, hst.2.1, ⟨fun _ _ => Nat.cast_nonneg _, fun u v => ?_, ?_⟩, ?_⟩
  · exact Nat.cast_le.mpr (hc u v)
  · intro v hs ht
    have h : (E.map (incoming f v)).sum = (E.map (outgoing f v)).sum := by
      by_cases hx : ∃ e ∈ E, e.1.1 = v.val ∨ e.1.2.1 = v.val
      · obtain ⟨e, he, hv⟩ := hx
        have hv' : atVertex E T f st v := by
          rcases hv with h | h
          · rw [← h]; exact (hr.2 e he).1
          · rw [← h]; exact (hr.2 e he).2
        exact (balance_sound (hv' (fun h => hs (Fin.ext h)) (fun h => ht (Fin.ext h)))).2 rfl
      · push Not at hx
        apply congrArg List.sum
        exact List.map_congr_left fun e he => by simp [incoming, outgoing, (hx e he).1, (hx e he).2]
    rw [← (totals hb f v).1, ← (totals hb f v).2] at h
    dsimp only
    exact_mod_cast h
  · have h := (balance_sound hr.1).1
    have hv := totals hb f (⟨st.2.1, hst.2.1⟩ : Fin i.1.1)
    rw [le_sub_iff_add_le]
    exact_mod_cast (show st.2.2 + (∑ u : Fin i.1.1, sparse E f st.2.1 u) ≤
      ∑ u : Fin i.1.1, sparse E f u st.2.1 by rw [hv.2, hv.1]; exact h)

private theorem entry_of_arc {i : Instance} {E : List Entry} (hE : E.map Prod.fst = i.1.2.1)
    {u v : ℕ} (h : (u, v) ∈ arcs i.1) : ∃ e ∈ E, e.1.1 = u ∧ e.1.2.1 = v := by
  unfold arcs at h
  rw [← hE, List.map_map, List.mem_map] at h
  simpa using h

private theorem sound {i : Instance} {c : Cert} (h : check i c) :
    WellFormed i ∧ DirectedTwoCommodityIntegralFlowCommonTerminalsFeasible i := by
  obtain ⟨hv, hE, hc, hf, hg, hr⟩ := h
  have hw := ((valid_iff i c.2).mp hv).1
  have hb := bounds hw hE
  have hcap (u v : Fin i.1.1) :
      sparse c.1 flow₁ u v + sparse c.1 flow₂ u v ≤ capacity i.1 u v := by
    by_cases ha : (u.val, v.val) ∈ arcs i.1
    · obtain ⟨e, he, hu, hv⟩ := entry_of_arc (i := i) hE ha
      have hm : e.1 ∈ i.1.2.1 := hE ▸ List.mem_map_of_mem he
      rw [← hu, ← hv, sparse_on hw hE he, sparse_on hw hE he, cap_on hw hm, (hc e he).1]
      exact (hc e he).2
    · rw [sparse_off (i := i) hE ha, sparse_off (i := i) hE ha]; exact Nat.zero_le _
  refine ⟨hw, fun u v => sparse c.1 flow₁ u v, fun u v => sparse c.1 flow₂ u v, hcap,
    routed_sound (i := i) hb hw.1.2.2.1 (fun u v => (Nat.le_add_right _ _).trans (hcap u v)) hf,
    routed_sound (i := i) hb hw.1.2.2.2 (fun u v => (Nat.le_add_left _ _).trans (hcap u v)) hg,
    ?_⟩
  intro r hmem u v hu hv
  obtain ⟨e, he, ha, hb⟩ := entry_of_arc (i := i) hE (hw.2.2.2.2 r hmem).1
  dsimp only
  rw [hu, hv, ← ha, ← hb, sparse_on hw hE he, sparse_on hw hE he]
  exact hr r hmem e he (Prod.ext ha hb)

/-! ### Constructing a certificate -/

private def counts (L : List Triple) : Table := L.map fun a => (L.map (mark a), 1)

private def rows (E : List Entry) (f : Entry → ℕ) (v d : ℕ) : Table :=
  let a := E.map (incoming f v)
  let b := E.map (outgoing f v)
  [(a, a.sum), (b, d + b.sum)]

private def sheet (E : List Entry) (f : Entry → ℕ) (st : Triple) : Table :=
  rows E f st.2.1 st.2.2 ++ E.flatMap fun e => rows E f e.1.1 0 ++ rows E f e.1.2.1 0

private def table (i : Instance) (E : List Entry) : Table :=
  counts i.1.2.1 ++ counts i.2 ++ sheet E flow₁ i.1.2.2.1 ++ sheet E flow₂ i.1.2.2.2

private theorem distinct_complete {L : List Triple} {T : Table} (hd : (L.map key).Nodup)
    (h : counts L ⊆ T) : distinct L T := by
  intro a ha
  exact ⟨(L.map (mark a), 1), h (List.mem_map_of_mem ha), rfl,
    (count_mark a L).trans (List.count_eq_one_of_mem hd (List.mem_map_of_mem ha))⟩

private theorem balance_complete {E : List Entry} {T : Table} {f : Entry → ℕ} {v d : ℕ}
    (h : rows E f v d ⊆ T) (hs : satisfies E f v d) : balance E T f v d := by
  exact ⟨_, h (List.mem_cons_self ..), rfl, rfl, _, h (List.mem_cons_of_mem _
    (List.mem_cons_self ..)), rfl, rfl, hs.1, fun hd => by simpa [hd] using hs.2 hd⟩

private theorem routed_complete {i : Instance} {E : List Entry} {T : Table} {f : Entry → ℕ}
    {st : Triple} (hb : bounded E i.1.1) (hpos : 0 < st.2.2) (hT : sheet E f st ⊆ T)
    (hr : CommodityFlow i.1 st (fun u v => sparse E f u v)) : routed E T f st := by
  obtain ⟨hs, ht, ⟨_, _, hc⟩, hd⟩ := hr
  have internal (v : ℕ) (hv : v < i.1.1) (hm : rows E f v 0 ⊆ T) : atVertex E T f st v := by
    intro h₁ h₂
    let u : Fin i.1.1 := ⟨v, hv⟩
    have h := hc u (fun h => h₁ (congrArg Fin.val h)) (fun h => h₂ (congrArg Fin.val h))
    dsimp only at h
    have he : (∑ w : Fin i.1.1, sparse E f w u) = ∑ w : Fin i.1.1, sparse E f u w := by
      exact_mod_cast h
    rw [(totals hb f u).1, (totals hb f u).2] at he
    apply balance_complete hm
    exact ⟨by rw [zero_add]; exact he.ge, fun _ => he⟩
  constructor
  · apply balance_complete (fun _ h => hT (List.mem_append_left _ h))
    rw [le_sub_iff_add_le] at hd
    let u : Fin i.1.1 := ⟨st.2.1, ht⟩
    have he : st.2.2 + (∑ w : Fin i.1.1, sparse E f u w) ≤ ∑ w : Fin i.1.1, sparse E f w u := by
      exact_mod_cast hd
    rw [(totals hb f u).1, (totals hb f u).2] at he
    exact ⟨he, fun h => (hpos.ne' h).elim⟩
  · intro e he
    have hm : rows E f e.1.1 0 ++ rows E f e.1.2.1 0 ⊆ T := fun _ h =>
      hT (List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, he, h⟩))
    exact ⟨internal _ (hb e he).1 (fun _ h => hm (List.mem_append_left _ h)),
      internal _ (hb e he).2 (fun _ h => hm (List.mem_append_right _ h))⟩

private def extend {n : ℕ} (F : Fin n → Fin n → ℕ) (a : Triple) :=
  if h : a.1 < n ∧ a.2.1 < n then F ⟨a.1, h.1⟩ ⟨a.2.1, h.2⟩ else 0

private def entries (i : Instance) (F G : Fin i.1.1 → Fin i.1.1 → ℕ) : List Entry :=
  i.1.2.1.map fun a => (a, extend F a, extend G a, extend F a + extend G a)

private theorem complete {i : Instance} (hw : WellFormed i)
    (hy : DirectedTwoCommodityIntegralFlowCommonTerminalsFeasible i) :
    ∃ E, check i (E, table i E) := by
  obtain ⟨F, G, hc, hf, hg, hr⟩ := hy
  let E := entries i F G
  have hE : E.map Prod.fst = i.1.2.1 := by simp [E, entries, Function.comp_def]
  have hb := bounds hw hE
  have get (e : Entry) (he : e ∈ E) :
      flow₁ e = F ⟨e.1.1, (hb e he).1⟩ ⟨e.1.2.1, (hb e he).2⟩ ∧
      flow₂ e = G ⟨e.1.1, (hb e he).1⟩ ⟨e.1.2.1, (hb e he).2⟩ ∧
      flow₁ e + flow₂ e = e.2.2.2 := by
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp he
    have h := hb _ he
    simp only [flow₁, flow₂, extend, dite_eq_left h, and_self]
  have pair (u v : Fin i.1.1) : sparse E flow₁ u v = F u v ∧ sparse E flow₂ u v = G u v := by
    by_cases ha : (u.val, v.val) ∈ arcs i.1
    · obtain ⟨e, he, hu, hv⟩ := entry_of_arc (i := i) hE ha
      have eu : (⟨e.1.1, (hb e he).1⟩ : Fin i.1.1) = u := Fin.ext hu
      have ev : (⟨e.1.2.1, (hb e he).2⟩ : Fin i.1.1) = v := Fin.ext hv
      rw [← hu, ← hv, sparse_on hw hE he, sparse_on hw hE he, (get e he).1,
        (get e he).2.1, eu, ev]
      exact ⟨rfl, rfl⟩
    · have h := hc u v
      rw [cap_off (i := i) ha] at h
      rw [sparse_off (i := i) hE ha, sparse_off (i := i) hE ha]; omega
  have hF : (fun u v : Fin i.1.1 => sparse E flow₁ u v) = F := funext fun u =>
    funext fun v => (pair u v).1
  have hG : (fun u v : Fin i.1.1 => sparse E flow₂ u v) = G := funext fun u =>
    funext fun v => (pair u v).2
  refine ⟨E, (valid_iff _ _).mpr ⟨hw, distinct_complete hw.1.1.1 ?_,
    distinct_complete hw.2.2.2.1 ?_⟩, hE, ?_, routed_complete (i := i) hb hw.1.2.2.1.2.2 ?_
      (hF.symm ▸ hf), routed_complete (i := i) hb hw.1.2.2.2.2.2 ?_ (hG.symm ▸ hg), ?_⟩
  · intro w h; simp [table, h]
  · intro w h; simp [table, h]
  · intro e he
    have hm : e.1 ∈ i.1.2.1 := hE ▸ List.mem_map_of_mem he
    refine ⟨(get e he).2.2, ?_⟩
    rw [← (get e he).2.2, (get e he).1, (get e he).2.1, ← cap_on hw hm]
    exact hc _ _
  · intro w h; simp [table, h]
  · intro w h; simp [table, h]
  · intro r hm e he hk
    rw [(get e he).1, (get e he).2.1]
    simp only [key, Prod.mk.injEq] at hk
    exact hr r hm _ _ hk.1 hk.2

/-! ### Bit length of the constructed certificate -/

private def fits (N : ℕ) (a : Triple) : Prop :=
  a.1.size ≤ N ∧ a.2.1.size ≤ N ∧ a.2.2.size ≤ N

private theorem field_bound {x : Bits} {a : Triple} (h : bitDecode x = some a) :
    fits (x.length + 1) a := by
  have nat {b : Bits} {n : ℕ} (hn : bitDecode b = some n) : n.size ≤ b.length + 1 := by
    have e : decodeNat b = n := Option.some.inj hn
    rw [← e, ← BinaryNatEncoding.length_encodeNat, ← normalizeNat_eq_encode_decode]
    exact Cslib.Complexity.FramedCNF.length_normalizeNat_le b
  obtain ⟨p, q, he, hp, hq⟩ := decoded_pair_parts h
  obtain ⟨r, s, hh, hr, hs⟩ := decoded_pair_parts hq
  unfold fits
  rw [he, hh, List.length_append, List.length_append, length_delimit, length_delimit]
  exact ⟨(nat hp).trans (by omega), (nat hr).trans (by omega), (nat hs).trans (by omega)⟩

private theorem input_bounds {x : Bits} {i : Instance} (hx : bitDecode x = some i) :
    i.1.2.1.length ≤ x.length + 1 ∧ i.2.length ≤ x.length + 1 ∧
    (∀ a ∈ i.1.2.1, fits (x.length + 1) a) ∧ i.1.2.2.1.2.2.size ≤ x.length + 1 ∧
      i.1.2.2.2.2.2.size ≤ x.length + 1 := by
  obtain ⟨p, q, h, hp, hq⟩ := decoded_pair_parts hx
  obtain ⟨m, r, h₁, _, hr⟩ := decoded_pair_parts hp
  obtain ⟨l, t, h₂, hl, ht⟩ := decoded_pair_parts hr
  obtain ⟨a, b, h₃, ha, hb⟩ := decoded_pair_parts ht
  have hA := decoded_list_length_le hl
  have hR := decoded_list_length_le hq
  have hs := (field_bound ha).2.2
  have hu := (field_bound hb).2.2
  simp only [h, h₁, h₂, h₃, List.length_append, length_delimit]
  refine ⟨hA.trans (by omega), hR.trans (by omega), ?_, hs.trans (by omega), hu.trans (by omega)⟩
  intro e he
  let cost (a : Triple) := max a.1.size (max a.2.1.size a.2.2.size) - 1
  have hc := sum_le_of_decode cost (fun x a h => by
    have hf := field_bound h
    unfold fits at hf
    unfold cost
    omega) hl
  have hm := (List.le_sum_of_mem (List.mem_map_of_mem (f := cost) he)).trans hc
  unfold cost at hm
  unfold fits
  omega

private theorem size_sum {N : ℕ} (l : List ℕ) (h : ∀ a ∈ l, a.size ≤ N) :
    l.sum.size ≤ N + l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := (h a (by simp)).trans (Nat.le_add_right N l.length)
    have hs := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    rw [List.sum_cons, List.length_cons, ← Nat.add_assoc, Nat.size_le, pow_succ, Nat.mul_two]
    exact Nat.add_lt_add (Nat.size_le.mp ha) (Nat.size_le.mp hs)

private def short (N : ℕ) (w : Row) : Prop :=
  w.1.length ≤ N ∧ (∀ a ∈ w.1, a.size ≤ N) ∧ w.2.size ≤ N + N + 1

private theorem short_rows {E : List Entry} {N d : ℕ} {f : Entry → ℕ} (hE : E.length ≤ N)
    (hf : ∀ e ∈ E, (f e).size ≤ N) (v : ℕ) (hd : d.size ≤ N) :
    ∀ w ∈ rows E f v d, short N w := by
  have hi : ∀ a ∈ E.map (incoming f v), a.size ≤ N := by
    intro a ha
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
    unfold incoming; split <;> [exact hf e he; simp]
  have ho : ∀ a ∈ E.map (outgoing f v), a.size ≤ N := by
    intro a ha
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
    unfold outgoing; split <;> [exact hf e he; simp]
  have hs := size_sum _ hi
  have ht := size_sum (N := N) (d :: E.map (outgoing f v)) (by
    rw [List.forall_mem_cons]; exact ⟨hd, ho⟩)
  simp only [List.length_map, List.length_cons, List.sum_cons] at hs ht
  intro w hw
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact ⟨by simpa, hi, by dsimp; omega⟩
  · exact ⟨by simpa, ho, by dsimp; omega⟩

private theorem short_sheet {E : List Entry} {N : ℕ} {f : Entry → ℕ} {st : Triple}
    (hE : E.length ≤ N) (hf : ∀ e ∈ E, (f e).size ≤ N) (hd : st.2.2.size ≤ N) :
    ∀ w ∈ sheet E f st, short N w := by
  intro w hw
  rcases List.mem_append.mp hw with h | h
  · exact short_rows hE hf _ hd w h
  obtain ⟨e, _, he⟩ := List.mem_flatMap.mp h
  rcases List.mem_append.mp he with h | h
  · exact short_rows hE hf e.1.1 (d := 0) (by simp) w h
  · exact short_rows hE hf e.1.2.1 (d := 0) (by simp) w h

private theorem short_counts {N : ℕ} {L : List Triple} (hp : 1 ≤ N) (hl : L.length ≤ N) :
    ∀ w ∈ counts L, short N w := by
  intro w hw
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hw
  refine ⟨by simpa, ?_, by simp⟩
  intro n hn
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp hn
  unfold mark; split <;> simp [hp]

private theorem len_pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (p : α × β) :
    (bitEncode p).length = 2 * (bitEncode p.1).length + 1 + (bitEncode p.2).length := by
  change (delimit (bitEncode p.1) ++ bitEncode p.2).length = _
  rw [List.length_append, length_delimit]

private theorem len_list {α : Type} [BitstringEncoding α] {m : ℕ} (L : List α)
    (h : ∀ a ∈ L, (bitEncode a).length ≤ m) : (bitEncode L).length ≤ L.length * (2 * m + 1) := by
  induction L with
  | nil => exact Nat.zero_le _
  | cons a L ih =>
    have ha := h a (List.mem_cons_self ..)
    have ht := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    change (delimit (bitEncode a) ++ bitEncode L).length ≤ _
    rw [List.length_append, length_delimit, List.length_cons, Nat.add_mul L.length]
    omega

private theorem length_bound {x : Bits} {i : Instance} {E : List Entry} (hx : bitDecode x = some i)
    (hc : check i (E, table i E)) :
    (bitEncode (E, table i E)).length ≤ 400 * (x.length + 1) ^ 3 := by
  let N := x.length + 1
  have hp : 1 ≤ N := Nat.succ_pos _
  obtain ⟨ha, hr, he, hs, ht⟩ := input_bounds hx
  obtain ⟨_, hE, hcap, _⟩ := hc
  change E.map Prod.fst = i.1.2.1 at hE
  have hl : E.length ≤ N := by simpa [← hE, N] using ha
  have fit (e : Entry) (hm : e ∈ E) : fits N e.1 ∧ fits N e.2 := by
    have h := he e.1 (hE ▸ List.mem_map_of_mem hm)
    obtain ⟨heq, hle⟩ := hcap e hm
    have hu := (Nat.size_le_size hle).trans h.2.2
    unfold flow₁ flow₂ at heq
    exact ⟨h, (Nat.size_le_size (show e.2.1 ≤ e.2.2.2 by omega)).trans hu,
      (Nat.size_le_size (show e.2.2.1 ≤ e.2.2.2 by omega)).trans hu, hu⟩
  have h₁ := short_sheet (f := flow₁) (st := i.1.2.2.1) hl (fun e h => (fit e h).2.1) hs
  have h₂ := short_sheet (f := flow₂) (st := i.1.2.2.2) hl (fun e h => (fit e h).2.2.1) ht
  have hw (w : Row) (h : w ∈ table i E) : short N w := by
    simp only [table, List.mem_append] at h
    rcases h with ((h | h) | h) | h
    · exact short_counts hp ha w h
    · exact short_counts hp hr w h
    · exact h₁ w h
    · exact h₂ w h
  have htr (a : Triple) (h : fits N a) : (bitEncode a).length ≤ 5 * N + 2 := by
    rw [len_pair, len_pair, BinaryNatEncoding.length_bitEncode, BinaryNatEncoding.length_bitEncode,
      BinaryNatEncoding.length_bitEncode]
    unfold fits at h; omega
  have heLen := len_list (m := 15 * N + 7) E fun e hm => by
    have h := htr _ (fit e hm).1
    have k := htr _ (fit e hm).2
    rw [len_pair]; omega
  have htLen := len_list (m := 2 * (N * (2 * N + 1)) + 1 + (N + N + 1)) (table i E) fun w h => by
    obtain ⟨hl, hf, hu⟩ := hw w h
    have hL := (list_nat_encode_length_le _ N hf).trans (Nat.mul_le_mul_right _ hl)
    rw [len_pair, BinaryNatEncoding.length_bitEncode]; omega
  have hsheet (f : Entry → ℕ) (st : Triple) : (sheet E f st).length = 2 + E.length * 4 := by
    simp [sheet, rows, List.length_flatMap]
    omega
  have htab : (table i E).length ≤ 10 * N + 4 := by
    simp only [table, List.length_append, hsheet, counts, List.length_map]
    omega
  rw [len_pair]
  have hL := heLen.trans (Nat.mul_le_mul_right _ hl)
  have hT := htLen.trans (Nat.mul_le_mul_right _ htab)
  change 2 * (bitEncode E).length + 1 + (bitEncode (table i E)).length ≤ 400 * N ^ 3
  have hsq := Nat.le_mul_of_pos_right N hp
  have hcu := Nat.le_mul_of_pos_right (N * N) hp
  nlinarith

/-- **DIRECTED TWO-COMMODITY INTEGRAL FLOW with `s₁ = s₂`, `t₁ = t₂` and commodity-restricted arcs
belongs to NP.** A yes-instance has a polynomially bounded certificate checkable in polynomial
time. -/
public theorem directedTwoCommodityIntegralFlowCommonTerminals_mem_NP :
    directedTwoCommodityIntegralFlowCommonTerminalsDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨V, hv, spec⟩ := verifier
  refine ⟨Polynomial.C 400 * (Polynomial.X + 1) ^ 3, V, hv, fun x => ?_⟩
  cases hx : bitDecode (α := Instance) x with
  | none => simp [directedTwoCommodityIntegralFlowCommonTerminalsDec, hx, spec]
  | some i =>
    simp only [directedTwoCommodityIntegralFlowCommonTerminalsDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hy⟩
      obtain ⟨E, hc⟩ := complete hw hy
      exact ⟨bitEncode (E, table i E), by simpa using length_bound hx hc,
        (spec _ _).mpr ⟨_, _, hx, bitDecode_bitEncode _, hc⟩⟩
    · rintro ⟨w, _, h⟩
      obtain ⟨j, c, hj, _, hc⟩ := (spec _ _).mp h
      obtain rfl := Option.some.inj (hx.symm.trans hj)
      exact sound hc

end MetaMathlibExt.Complexity.NPComplete.DirectedTwoCommodityIntegralFlowCommonTerminals

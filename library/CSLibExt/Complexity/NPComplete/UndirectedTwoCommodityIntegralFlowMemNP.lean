/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UndirectedTwoCommodityIntegralFlowDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# UNDIRECTED TWO-COMMODITY INTEGRAL FLOW belongs to NP

The certificate gives each commodity as a list of triples `(u, v, amount)`. The verifier
adds all records for an ordered pair, so it need not check uniqueness in the certificate.
It checks conservation only at endpoints that occur in the list, never iterating up to
the binary vertex count. For completeness one record per orientation of each edge suffices.

To compute a sum with a selection predicate, a loop over frames collects the selected
third fields (or ones, for counting) and zeros elsewhere. The target of the PARTITION to
SUBSET SUM reduction gives their binary sum, even on noncanonical decodable inputs.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UndirectedTwoCommodityIntegralFlow

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private theorem decodePair {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {s t : List Bool} {a : α} {b : β} (hs : bitDecode s = some a) (ht : bitDecode t = some b) :
    bitDecode (delimit s ++ t) = some (a, b) := by
  have h : (bitDecode (α := α × β) (delimit s ++ t)).isSome := by
    simp [decode_pair_isSome, undelimit_delimit, hs, ht]
  obtain ⟨⟨u, v⟩, huv⟩ := Option.isSome_iff_exists.mp h
  have hf := decode_pair_fields huv
  simp only [firstFrame_delimit, afterFrame_delimit, hs, ht, Option.some.injEq] at hf
  rwa [← hf.1, ← hf.2] at huv

private abbrev Bits := List Bool
private abbrev Triple := ℕ × ℕ × ℕ
private abbrev Records := List Triple
private abbrev Input := UndirectedTwoCommodityIntegralFlowInstance
private abbrev Cert := Records × Records

/-! ### Polynomial-time operations on decoded fields -/

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

-- The raw operation must work on every representation of its input, not only `bitEncode`.
private def Reads (f : α → β) : Prop :=
  ∃ r : Bits → Bits, IsPolyTime r ∧ ∀ s a, bitDecode s = some a → bitDecode (r s) = some (f a)

private def Tests (p : α → Prop) : Prop :=
  ∃ t : Bits → Bool, IsPolyTime t ∧ ∀ s a, bitDecode s = some a → (t s = true ↔ p a)

private theorem readsId : Reads (fun a : α => a) :=
  ⟨id, ⟨Turing.idComputableInPolyTime bitEncode⟩, fun _ _ h => h⟩

private theorem Reads.fst {f : α → β × γ} (hf : Reads f) : Reads fun a => (f a).1 := by
  obtain ⟨r, hr, h⟩ := hf
  exact ⟨_, hr.comp polyFirstFrame, fun s a ha => (decode_pair_fields (h s a ha)).1⟩

private theorem Reads.snd {f : α → β × γ} (hf : Reads f) : Reads fun a => (f a).2 := by
  obtain ⟨r, hr, h⟩ := hf
  exact ⟨_, hr.comp polyAfterFrame, fun s a ha => (decode_pair_fields (h s a ha)).2⟩

private theorem Reads.up {f : α → β} (hf : Reads f) : Reads fun a : α × Triple => f a.1 := by
  obtain ⟨r, hr, h⟩ := hf
  exact ⟨_, polyFirstFrame.comp hr, fun _ _ ha => h _ _ (decode_pair_fields ha).1⟩

private theorem readRecord : Reads fun a : α × Triple => a.2 := readsId.snd

private theorem readConst (n : ℕ) : Reads fun _ : α => n :=
  ⟨_, polyConst (bitEncode n), fun _ _ _ => bitDecode_bitEncode n⟩

variable {p q : α → Prop} {f g : α → ℕ}

private theorem Reads.lt (hf : Reads f) (hg : Reads g) : Tests fun a => f a < g a := by
  obtain ⟨r, hr, h⟩ := hf
  obtain ⟨t, ht, k⟩ := hg
  refine ⟨_, polyNatLt hr ht, fun s a ha => ?_⟩
  rw [decide_eq_true_eq, Option.some.inj (h s a ha), Option.some.inj (k s a ha)]

private theorem Reads.eq (hf : Reads f) (hg : Reads g) : Tests fun a => f a = g a := by
  obtain ⟨r, hr, h⟩ := hf
  obtain ⟨t, ht, k⟩ := hg
  refine ⟨_, polyNatEq hr ht, fun s a ha => ?_⟩
  rw [decide_eq_true_eq, Option.some.inj (h s a ha), Option.some.inj (k s a ha)]

private theorem Tests.not (hp : Tests p) : Tests fun a => ¬ p a := by
  obtain ⟨t, ht, h⟩ := hp
  exact ⟨_, polyNotB ht, fun s a ha => by simp [← h s a ha]⟩

private theorem Reads.le (hf : Reads f) (hg : Reads g) : Tests fun a => f a ≤ g a := by
  simpa only [not_lt] using (hg.lt hf).not

private theorem Tests.and (hp : Tests p) (hq : Tests q) : Tests fun a => p a ∧ q a := by
  obtain ⟨r, hr, h⟩ := hp
  obtain ⟨t, ht, k⟩ := hq
  exact ⟨_, combine Bool.and hr ht, fun s a ha => by simp [h s a ha, k s a ha]⟩

private theorem Tests.or (hp : Tests p) (hq : Tests q) : Tests fun a => p a ∨ q a := by
  obtain ⟨r, hr, h⟩ := hp
  obtain ⟨t, ht, k⟩ := hq
  exact ⟨_, combine Bool.or hr ht, fun s a ha => by simp [h s a ha, k s a ha]⟩

-- The test runs with the old context and the current record as its two input fields.
private theorem Reads.all {l : α → Records} (hl : Reads l) {P : α → Triple → Prop}
    (hp : Tests fun a : α × Triple => P a.1 a.2) : Tests fun a => ∀ e ∈ l a, P a e := by
  classical
  obtain ⟨r, hr, h⟩ := hl
  obtain ⟨t, ht, k⟩ := hp
  have hi : IsPolyTime (fun s : Bits => s) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  refine ⟨_, polyAllF (P := fun c x => t (delimit c ++ x))
    ((polyPack polyFirstFrame polyAfterFrame).comp ht) hi hr, fun s a ha => ?_⟩
  rw [allF_decode (h s a ha) (Q := fun e => decide (P a e)) ?_, List.all_eq_true]
  · simp
  · intro b e he
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact k _ (a, e) (decodePair ha he)

-- Extract the target field, which the reduction sets to the sum of all input numbers.
private def total (s : Bits) := firstFrame (Partition.reduceToSubsetSum s)

private theorem polyTotal : IsPolyTime total :=
  Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp polyFirstFrame

private theorem total_eq {s : Bits} {ns : List ℕ} (h : bitDecode s = some ns) :
    bitDecode (total s) = some ns.sum := by
  rw [total, Partition.reduceToSubsetSum, h]
  simp only [Cslib.Complexity.Karp.encodeSS, firstFrame_delimit]
  exact bitDecode_bitEncode ns.sum

private theorem Reads.add (hf : Reads f) (hg : Reads g) : Reads fun a => f a + g a := by
  obtain ⟨r, hr, h⟩ := hf
  obtain ⟨t, ht, k⟩ := hg
  refine ⟨_, (polyPack hr (polyPack ht (polyConst []))).comp polyTotal, fun s a ha => ?_⟩
  have hd : bitDecode (delimit (r s) ++ (delimit (t s) ++ [])) = some [f a, g a] := by
    rw [decode_list_delimit, decode_list_delimit, h s a ha, k s a ha]
    rfl
  simpa using total_eq hd

/-! ### Collecting summands in a bounded loop -/

-- State: unchanged context, unread records and a reversed list of summands.
private def packState (c xs acc : Bits) := delimit c ++ (delimit xs ++ acc)

private def collect (w : Bits → Bits → Bits) (s : Bits) : Bits :=
  let xs := firstFrame (afterFrame s)
  if xs.isEmpty then s else
    packState (firstFrame s) (afterFrame xs)
      (delimit (w (firstFrame s) (firstFrame xs)) ++ afterFrame (afterFrame s))

-- Removing a record pays for the summand's frame, up to a constant. This bound holds
-- even on malformed states, as required for polynomial-time iteration.
private theorem collect_length {w : Bits → Bits → Bits}
    (hw : ∀ c x, (w c x).length ≤ x.length + 1) (s : Bits) :
    (collect w s).length ≤ s.length + 5 := by
  have := length_frames s
  have := length_frames (afterFrame s)
  have := length_frames (firstFrame (afterFrame s))
  have := hw (firstFrame s) (firstFrame (firstFrame (afterFrame s)))
  simp only [collect, packState]
  split
  · omega
  · simp only [List.length_append, length_delimit]
    omega

private theorem polyCollect {w : Bits → Bits → Bits}
    (hw : IsPolyTime fun s => w (firstFrame s) (afterFrame s)) : IsPolyTime (collect w) := by
  have hx := polyAfterFrame.comp polyFirstFrame
  have h : IsPolyTime fun s => w (firstFrame s) (firstFrame (firstFrame (afterFrame s))) := by
    simpa only [Function.comp_def, firstFrame_delimit, afterFrame_delimit] using
      (polyPack polyFirstFrame (hx.comp polyFirstFrame)).comp hw
  have hi : IsPolyTime (fun s : Bits => s) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  exact polyIte (hx.comp polyIsEmpty) hi (polyPack polyFirstFrame
    (polyPack (hx.comp polyAfterFrame) (polyPack h (polyAfterFrame.comp polyAfterFrame))))

private theorem collect_sum (w : Bits → Bits → Bits) (c : Bits) (v : Triple → ℕ)
    (hw : ∀ x e, bitDecode x = some e → bitDecode (w c x) = some (v e))
    {bs : List Bits} {es : Records}
    (h : List.Forall₂ (fun b e => bitDecode b = some e) bs es)
    (n : ℕ) (hn : es.length ≤ n) {acc : Bits} {ns : List ℕ} (ha : bitDecode acc = some ns) :
    bitDecode (total (afterFrame (afterFrame
      ((collect w)^[n] (packState c (bs.map delimit).flatten acc))))) =
      some ((es.map v).sum + ns.sum) := by
  induction h generalizing n acc ns with
  | nil =>
    have he : collect w (packState c [] acc) = packState c [] acc := by
      simp [collect, packState]
    rw [List.map_nil, List.flatten_nil, Function.iterate_fixed he]
    simpa [packState] using total_eq ha
  | @cons x e bs es hx _ ih =>
    cases n with
    | zero => simp at hn
    | succ n =>
      have hne : (delimit x ++ (bs.map delimit).flatten).isEmpty = false := by
        cases x <;> rfl
      have hs : collect w (packState c (delimit x ++ (bs.map delimit).flatten) acc) =
          packState c (bs.map delimit).flatten (delimit (w c x) ++ acc) := by
        simp [collect, packState, hne]
      have ha' : bitDecode (delimit (w c x) ++ acc) = some (v e :: ns) := by
        simp [decode_list_delimit, hw x e hx, ha]
      rw [List.map_cons, List.flatten_cons, Function.iterate_succ_apply, hs,
        ih n (by simpa using hn) ha']
      simp [add_assoc, add_left_comm]

private theorem Reads.sum {l : α → Records} (hl : Reads l) (v : α → Triple → ℕ)
    (w : Bits → Bits → Bits) (hw : IsPolyTime fun s => w (firstFrame s) (afterFrame s))
    (hb : ∀ c x, (w c x).length ≤ x.length + 1)
    (he : ∀ c a, bitDecode c = some a → ∀ x e, bitDecode x = some e →
      bitDecode (w c x) = some (v a e)) : Reads fun a => ((l a).map (v a)).sum := by
  obtain ⟨r, hr, h⟩ := hl
  have hinit : IsPolyTime fun s => packState s (r s) [] :=
    polyPack (show IsPolyTime (fun s : Bits => s) from ⟨Turing.idComputableInPolyTime bitEncode⟩)
      (polyPack hr (polyConst []))
  have hiter := (polyCollect hw).iterate 15 fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := collect_length hb s
    omega
  refine ⟨_, ((((hinit.comp hiter).comp polyAfterFrame).comp polyAfterFrame).comp polyTotal),
    fun s a ha => ?_⟩
  have hl := h s a ha
  have hn : (l a).length ≤ (bitEncode (packState s (r s) [])).length + 1 := by
    have := decoded_list_length_le hl
    rw [length_bitEncode_bits]
    simp only [packState, List.length_append, length_delimit]
    omega
  change (undelimitBlocks (r s)).bind (List.mapM bitDecode) = some (l a) at hl
  obtain ⟨bs, hbs, hm⟩ := Option.bind_eq_some_iff.mp hl
  dsimp only [Function.comp_apply]
  rw [blocks_decode_sound hbs] at hn ⊢
  simpa only [List.sum_nil, add_zero] using collect_sum w s (v a) (he s a ha)
    (List.mapM_eq_some_iff_forall₂.mp hm) _ hn (acc := []) (ns := []) rfl

private theorem Reads.selected {l : α → Records} (hl : Reads l) (P : α → Triple → Prop)
    [∀ a e, Decidable (P a e)] (hp : Tests fun a : α × Triple => P a.1 a.2)
    (v : Triple → ℕ) (r : Bits → Bits) (hr : IsPolyTime r) (hb : ∀ x, (r x).length ≤ x.length + 1)
    (he : ∀ x e, bitDecode x = some e → bitDecode (r x) = some (v e)) :
    Reads fun a => ((l a).map fun e => if P a e then v e else 0).sum := by
  obtain ⟨t, ht, h⟩ := hp
  refine hl.sum (fun a e => if P a e then v e else 0)
    (fun c x => if t (delimit c ++ x) then r x else [])
    (polyIte ((polyPack polyFirstFrame polyAfterFrame).comp ht)
      (polyAfterFrame.comp hr) (polyConst [])) ?_ ?_
  · intro c x
    split
    · exact hb x
    · simp
  · intro c a ha x e hx
    have ht' := h (delimit c ++ x) (a, e) (decodePair ha hx)
    dsimp only at ht'
    rw [if_congr ht' rfl rfl]
    split
    · exact he x e hx
    · rfl

/-! ### The checks on records -/

private def key (e : Triple) := (e.1, e.2.1)

private def amount (L : Records) (u v : ℕ) :=
  (L.map fun e => if e.1 = u ∧ e.2.1 = v then e.2.2 else 0).sum

private def incoming (L : Records) (v : ℕ) :=
  (L.map fun e => if e.2.1 = v then e.2.2 else 0).sum

private def outgoing (L : Records) (u : ℕ) :=
  (L.map fun e => if e.1 = u then e.2.2 else 0).sum

private def Joins (e : Triple) (u v : ℕ) : Prop :=
  (e.1 = u ∧ e.2.1 = v) ∨ (e.1 = v ∧ e.2.1 = u)

private def Supported (E L : Records) : Prop :=
  ∀ a ∈ L, ∃ e ∈ E, Joins e a.1 a.2.1

private def VertexBalanced (st : Triple) (L : Records) (v : ℕ) : Prop :=
  v = st.1 ∨ v = st.2.1 ∨ incoming L v = outgoing L v

private def Valid (E : Records) (st : Triple) (L : Records) : Prop :=
  Supported E L ∧ st.2.2 + outgoing L st.2.1 ≤ incoming L st.2.1 ∧
    ∀ a ∈ L, VertexBalanced st L a.1 ∧ VertexBalanced st L a.2.1

private def load (C : Cert) (u v : ℕ) :=
  amount C.1 u v + amount C.1 v u + amount C.2 u v + amount C.2 v u

private def Accepts (i : Input) (C : Cert) : Prop :=
  WellFormed i ∧ (∀ e ∈ i.2.1, load C e.1 e.2.1 ≤ e.2.2) ∧
    Valid i.2.1 i.2.2.1 C.1 ∧ Valid i.2.1 i.2.2.2 C.2

variable {L E : α → Records} {u v : α → ℕ} {st : α → Triple}

private theorem Reads.weights (hl : Reads L) (P : α → Triple → Prop)
    [∀ a e, Decidable (P a e)] (hp : Tests fun a : α × Triple => P a.1 a.2) :
    Reads fun a => ((L a).map fun e => if P a e then e.2.2 else 0).sum := by
  refine hl.selected P hp (fun e => e.2.2) _ (polyAfterFrame.comp polyAfterFrame) ?_ ?_
  · intro x
    exact ((length_afterFrame_le _).trans (length_afterFrame_le x)).trans (Nat.le_succ _)
  · exact fun _ _ hx => (decode_pair_fields (decode_pair_fields hx).2).2

private theorem Reads.amount (hl : Reads L) (hu : Reads u) (hv : Reads v) :
    Reads fun a => UndirectedTwoCommodityIntegralFlow.amount (L a) (u a) (v a) :=
  hl.weights (fun a e => e.1 = u a ∧ e.2.1 = v a)
    ((readRecord.fst.eq hu.up).and (readRecord.snd.fst.eq hv.up))

private theorem Reads.inflow (hl : Reads L) (hv : Reads v) : Reads fun a => incoming (L a) (v a) :=
  hl.weights (fun a e => e.2.1 = v a) (readRecord.snd.fst.eq hv.up)

private theorem Reads.outflow (hl : Reads L) (hv : Reads v) : Reads fun a => outgoing (L a) (v a) :=
  hl.weights (fun a e => e.1 = v a) (readRecord.fst.eq hv.up)

private theorem testsVertexBalanced (hs : Reads st) (hl : Reads L) (hv : Reads v) :
    Tests fun a => VertexBalanced (st a) (L a) (v a) :=
  (hv.eq hs.fst).or ((hv.eq hs.snd.fst).or ((hl.inflow hv).eq (hl.outflow hv)))

private theorem testsMatch (hu : Reads u) (hv : Reads v) :
    Tests fun a : α × Triple => a.2.1 = u a.1 ∧ a.2.2.1 = v a.1 :=
  (readRecord.fst.eq hu.up).and (readRecord.snd.fst.eq hv.up)

private theorem testsSupported (hE : Reads E) (hl : Reads L) :
    Tests fun a => Supported (E a) (L a) := by
  refine hl.all (P := fun a e => ∃ d ∈ E a, Joins d e.1 e.2.1) ?_
  have ht : Tests fun a : α × Triple => ¬ ∀ d ∈ E a.1, ¬ Joins d a.2.1 a.2.2.1 :=
    (hE.up.all (P := fun a d => ¬ Joins d a.2.1 a.2.2.1)
      ((testsMatch readRecord.fst readRecord.snd.fst).or
        (testsMatch readRecord.snd.fst readRecord.fst)).not).not
  simpa only [not_forall, not_not, exists_prop] using ht

private theorem testsValid (hE : Reads E) (hs : Reads st) (hl : Reads L) :
    Tests fun a => Valid (E a) (st a) (L a) :=
  (testsSupported hE hl).and (((hs.snd.snd.add (hl.outflow hs.snd.fst)).le
    (hl.inflow hs.snd.fst)).and (hl.all (P := fun a e =>
      VertexBalanced (st a) (L a) e.1 ∧ VertexBalanced (st a) (L a) e.2.1)
        ((testsVertexBalanced hs.up hl.up readRecord.fst).and
          (testsVertexBalanced hs.up hl.up readRecord.snd.fst))))

private theorem count_key (es : Records) (a b : ℕ) :
    (es.map key).count (a, b) =
      (es.map fun e => if e.1 = a ∧ e.2.1 = b then 1 else 0).sum := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [List.count_cons, ih, key, add_comm]

-- Unlike the flow lists, the instance must not repeat an endpoint pair. Count occurrences
-- of each listed key by summing one for every match; reversed pairs are checked separately.
private theorem testsNodup (hE : Reads E) : Tests fun a => ((E a).map key).Nodup := by
  have hiff (es : Records) : (es.map key).Nodup ↔ ∀ e ∈ es,
      (es.map fun d => if d.1 = e.1 ∧ d.2.1 = e.2.1 then 1 else 0).sum ≤ 1 := by
    simp only [← count_key, List.nodup_iff_count_le_one]
    refine ⟨fun h e _ => h _, fun h p => ?_⟩
    by_cases hp : p ∈ es.map key
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
      exact h e he
    · simp [List.count_eq_zero_of_not_mem hp]
  simp only [hiff]
  refine hE.all (P := fun a e =>
    ((E a).map fun d => if d.1 = e.1 ∧ d.2.1 = e.2.1 then 1 else 0).sum ≤ 1) ?_
  exact (hE.up.selected (fun a d => d.1 = a.2.1 ∧ d.2.1 = a.2.2.1)
    (testsMatch readRecord.fst readRecord.snd.fst) (fun _ => 1) _ (polyConst [true])
    (fun _ => Nat.succ_le_succ (Nat.zero_le _)) (fun _ _ _ => rfl)).le (readConst 1)

private theorem testsBounds (hs : Reads st) (hu : Reads u) :
    Tests fun a => (st a).1 < u a ∧ (st a).2.1 < u a ∧ 0 < (st a).2.2 :=
  (hs.fst.lt hu).and ((hs.snd.fst.lt hu).and ((readConst 0).lt hs.snd.snd))

private theorem testsWellFormed {i : α → Input} (hi : Reads i) :
    Tests fun a => WellFormed (i a) := by
  have hE := hi.snd.fst
  have he : Tests fun a => ∀ e ∈ (i a).2.1, e.1 < (i a).1 ∧ e.2.1 < (i a).1 ∧
      e.1 ≠ e.2.1 ∧ ∀ d ∈ (i a).2.1, ¬ (d.1 = e.2.1 ∧ d.2.1 = e.1) := by
    refine hE.all (P := fun a e => e.1 < (i a).1 ∧ e.2.1 < (i a).1 ∧
      e.1 ≠ e.2.1 ∧ ∀ d ∈ (i a).2.1, ¬ (d.1 = e.2.1 ∧ d.2.1 = e.1)) ?_
    exact (readRecord.fst.lt hi.fst.up).and ((readRecord.snd.fst.lt hi.fst.up).and
      ((readRecord.fst.eq readRecord.snd.fst).not.and (hE.up.all
        (P := fun a d => ¬ (d.1 = a.2.2.1 ∧ d.2.1 = a.2.1))
          (testsMatch readRecord.snd.fst readRecord.fst).not)))
  have hp := hE.all (P := fun _ e => 0 < e.2.2) ((readConst 0).lt readRecord.snd.snd)
  have h := ((testsNodup hE).and he).and (hp.and
    ((testsBounds hi.snd.snd.fst hi.fst).and (testsBounds hi.snd.snd.snd hi.fst)))
  simp only [WellFormed, endpoints, List.forall_mem_map]
  simpa only [List.mem_map, not_exists, not_and, Prod.mk.injEq] using! h

private theorem testsAccepts : Tests fun a : Input × Cert => Accepts a.1 a.2 := by
  have hi : Reads fun a : Input × Cert => a.1 := readsId.fst
  have hc : Reads fun a : Input × Cert => a.2 := readsId.snd
  refine (testsWellFormed hi).and (Tests.and ?_
    ((testsValid hi.snd.fst hi.snd.snd.fst hc.fst).and
      (testsValid hi.snd.fst hi.snd.snd.snd hc.snd)))
  refine hi.snd.fst.all (P := fun a e => load a.2 e.1 e.2.1 ≤ e.2.2) ?_
  have hL := hc.fst.up
  have hR := hc.snd.up
  have hu := (readRecord (α := Input × Cert)).fst
  have hv := (readRecord (α := Input × Cert)).snd.fst
  exact ((((hL.amount hu hv).add (hL.amount hv hu)).add (hR.amount hu hv)).add
    (hR.amount hv hu)).le readRecord.snd.snd

/-! ### From sparse records to flows -/

private def Hits (i : Input) (u v : ℕ) : Prop := ∃ e ∈ i.2.1, Joins e u v

variable {i : Input} {x y : ℕ} {es : Records}

private theorem edgeInfo (hw : WellFormed i) {e : Triple} (he : e ∈ i.2.1) :
    e.1 < i.1 ∧ e.2.1 < i.1 ∧ e.1 ≠ e.2.1 ∧ (e.2.1, e.1) ∉ endpoints i :=
  hw.1.2 (key e) (List.mem_map.mpr ⟨e, he, rfl⟩)

private theorem Hits.bounds (hh : Hits i x y) (hw : WellFormed i) : x < i.1 ∧ y < i.1 ∧ x ≠ y := by
  obtain ⟨e, he, h⟩ := hh
  obtain ⟨hu, hv, hn, -⟩ := edgeInfo hw he
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hu, hv, hn⟩
  · exact ⟨hv, hu, hn.symm⟩

private theorem hits_iff : Hits i x y ↔ (x, y) ∈ endpoints i ∨ (y, x) ∈ endpoints i := by
  simp only [Hits, Joins, endpoints, List.mem_map, Prod.mk.injEq, and_or_left, exists_or]

private theorem adj_iff_hits (hw : WellFormed i) (a b : Fin i.1) :
    (Graph i).Adj a b ↔ Hits i a b := by
  change (a ≠ b ∧ ((a.val, b.val) ∈ endpoints i ∨ (b.val, a.val) ∈ endpoints i)) ↔ _
  rw [← hits_iff]
  exact and_iff_right_of_imp fun h he => (h.bounds hw).2.2 (congrArg Fin.val he)

private theorem lookup (i : Input) (x y : ℕ) :
    (¬ Hits i x y ∧ capacity i x y = 0) ∨
      ∃ e ∈ i.2.1, Joins e x y ∧ capacity i x y = e.2.2 := by
  unfold capacity
  cases h : i.2.1.find? (fun e => (e.1 = x ∧ e.2.1 = y) ∨ (e.1 = y ∧ e.2.1 = x)) with
  | none =>
    left
    refine ⟨?_, rfl⟩
    rintro ⟨e, he, hj⟩
    exact List.find?_eq_none.mp h e he (by simpa [Joins] using hj)
  | some e =>
    right
    exact ⟨e, List.mem_of_find?_eq_some h, by simpa [Joins] using List.find?_some h, rfl⟩

private theorem capacity_edge (hw : WellFormed i) {e : Triple} (he : e ∈ i.2.1) :
    capacity i e.1 e.2.1 = e.2.2 := by
  rcases lookup i e.1 e.2.1 with ⟨hn, -⟩ | ⟨d, hd, hj, hc⟩
  · exact (hn ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩).elim
  rcases hj with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · have hde := List.inj_on_of_nodup_map (f := key) hw.1.1 hd he (Prod.ext h₁ h₂)
    exact hde ▸ hc
  · exact ((edgeInfo hw he).2.2.2 (List.mem_map.mpr ⟨d, hd, Prod.ext h₁ h₂⟩)).elim

private theorem amount_zero (hs : Supported i.2.1 es) (hn : ¬ Hits i x y) : amount es x y = 0 := by
  unfold amount
  have h : ∀ e ∈ es, ¬ (e.1 = x ∧ e.2.1 = y) := by
    rintro e he ⟨rfl, rfl⟩
    exact hn (hs e he)
  rw [List.map_congr_left (g := fun _ => 0) (fun e he => ite_eq_right (h e he)), List.sum_map_zero]

-- Each record contributes exactly once to the sum over the opposite endpoint.
private theorem sums (hw : WellFormed i) (hs : Supported i.2.1 es) (v : Fin i.1) :
    (∑ u : Fin i.1, amount es u v) = incoming es v ∧
      (∑ u : Fin i.1, amount es v u) = outgoing es v := by
  induction es with
  | nil => simp [amount, incoming, outgoing]
  | cons e es ih =>
    obtain ⟨hin, hout⟩ := ih (fun a ha => hs a (List.mem_cons_of_mem _ ha))
    have hh : Hits i e.1 e.2.1 := hs e List.mem_cons_self
    obtain ⟨ha, hb, -⟩ := hh.bounds hw
    let a : Fin i.1 := ⟨e.1, ha⟩
    let b : Fin i.1 := ⟨e.2.1, hb⟩
    have h₁ (u : Fin i.1) : (e.1 = u.val) ↔ a = u := by rw [Fin.ext_iff]
    have h₂ (u : Fin i.1) : (e.2.1 = u.val) ↔ b = u := by rw [Fin.ext_iff]
    simp only [amount, incoming, outgoing, List.map_cons, List.sum_cons, Finset.sum_add_distrib]
    unfold amount incoming at hin
    unfold amount outgoing at hout
    rw [hin, hout]
    simp [h₁, h₂, ite_and, @and_comm (a = v)]

private theorem valid_iff {st : Triple} (hw : WellFormed i) (hs : Supported i.2.1 es)
    (h₁ : st.1 < i.1) (h₂ : st.2.1 < i.1)
    (hc : ∀ a b : Fin i.1, amount es a b ≤ capacity i a b) :
    Valid i.2.1 st es ↔ CommodityFlow i st (fun a b => amount es a b) := by
  let s : Fin i.1 := ⟨st.1, h₁⟩
  let t : Fin i.1 := ⟨st.2.1, h₂⟩
  have conservation (v : Fin i.1) :
      (∑ u : Fin i.1, (amount es u v : ℝ)) = ∑ u : Fin i.1, (amount es v u : ℝ) ↔
        incoming es v = outgoing es v := by
    rw [← (sums hw hs v).1, ← (sums hw hs v).2]
    norm_cast
  have req : (st.2.2 : ℝ) ≤ (∑ u : Fin i.1, (amount es u t : ℝ)) -
      ∑ u : Fin i.1, (amount es t u : ℝ) ↔ st.2.2 + outgoing es t ≤ incoming es t := by
    rw [le_sub_iff_add_le, ← (sums hw hs t).1, ← (sums hw hs t).2]
    norm_cast
  constructor
  · rintro ⟨-, hr, h⟩
    refine ⟨h₁, h₂, ⟨fun _ _ => Nat.cast_nonneg _, fun a b => Nat.cast_le.mpr (hc a b),
      fun v hvs hvt => (conservation v).mpr ?_⟩, req.mpr hr⟩
    have hf (hb : VertexBalanced st es v) := hb.resolve_left (fun he => hvs (Fin.ext he))
      |>.resolve_left (fun he => hvt (Fin.ext he))
    by_cases hv : ∃ e ∈ es, e.1 = v.val ∨ e.2.1 = v.val
    · obtain ⟨e, he, heq⟩ := hv
      rcases heq with heq | heq
      · exact hf (heq ▸ (h e he).1)
      · exact hf (heq ▸ (h e he).2)
    · push Not at hv
      unfold incoming outgoing
      rw [List.map_congr_left (g := fun _ => 0) (fun e he => ite_eq_right (hv e he).2),
        List.map_congr_left (g := fun _ => 0) (fun e he => ite_eq_right (hv e he).1)]
  · rintro ⟨_, _, ⟨-, -, h⟩, hr⟩
    have hb (z : ℕ) (hz : z < i.1) : VertexBalanced st es z := by
      by_cases hzs : z = st.1
      · exact Or.inl hzs
      by_cases hzt : z = st.2.1
      · exact Or.inr (Or.inl hzt)
      exact Or.inr (Or.inr ((conservation ⟨z, hz⟩).mp
        (h _ (fun he => hzs (congrArg Fin.val he)) (fun he => hzt (congrArg Fin.val he)))))
    refine ⟨hs, req.mp hr, fun e he => ?_⟩
    have hh : Hits i e.1 e.2.1 := hs e he
    exact ⟨hb _ (hh.bounds hw).1, hb _ (hh.bounds hw).2.1⟩

private theorem sound {C : Cert} (h : Accepts i C) :
    WellFormed i ∧ UndirectedTwoCommodityIntegralFlowFeasible i := by
  obtain ⟨hw, hj, hL, hR⟩ := h
  have hc (a b : Fin i.1) : load C a b ≤ capacity i a b := by
    rcases lookup i a b with ⟨hn, hz⟩ | ⟨e, he, h, hc⟩
    · have hn' : ¬ Hits i b a := by rw [hits_iff, or_comm, ← hits_iff]; exact hn
      simp [load, amount_zero hL.1 hn, amount_zero hL.1 hn', amount_zero hR.1 hn,
        amount_zero hR.1 hn', hz]
    · rw [hc]
      have hh := hj e he
      rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · rwa [h₁, h₂] at hh
      · rw [h₁, h₂] at hh
        unfold load at hh ⊢
        omega
  refine ⟨hw, fun a b => amount C.1 a b, fun a b => amount C.2 a b, fun a b _ => hc a b,
    (valid_iff hw hL.1 hw.2.2.1.1 hw.2.2.1.2.1 ?_).mp hL,
    (valid_iff hw hR.1 hw.2.2.2.1 hw.2.2.2.2.1 ?_).mp hR⟩ <;>
    intro a b <;> have := hc a b <;> unfold load at this <;> omega

/-! ### Writing one record per orientation -/

open MaximumWeightConnectedSubgraph (size_decodeNat_le length_encode_list_le)

private def arcs (i : Input) : Finset (ℕ × ℕ) :=
  (endpoints i ++ (endpoints i).map Prod.swap).toFinset

private theorem mem_arcs : (x, y) ∈ arcs i ↔ Hits i x y := by
  rw [hits_iff]
  simp [arcs]

private theorem sizes {s : Bits} (hi : bitDecode s = some i) (a b : Fin i.1) :
    i.1.size ≤ s.length + 1 ∧ (capacity i a b).size ≤ s.length + 1 := by
  have hn := size_decodeNat_le (firstFrame s)
  rw [Option.some.inj (decode_pair_fields hi).1] at hn
  have := length_frames s
  refine ⟨by omega, ?_⟩
  rcases lookup i a b with ⟨-, hz⟩ | ⟨e, he, -, hc⟩
  · simp [hz]
  rw [hc]
  have hE := (decode_pair_fields (decode_pair_fields hi).2).1
  have hs := sum_le_of_decode (fun d : Triple => d.2.2.size) (fun q d hd => by
    have hh := size_decodeNat_le (afterFrame (afterFrame q))
    rw [Option.some.inj (decode_pair_fields (decode_pair_fields hd).2).2] at hh
    obtain ⟨p, r, rfl, -, -⟩ := decoded_pair_parts hd
    rw [afterFrame_delimit] at hh
    apply hh.trans
    have := length_afterFrame_le r
    simp only [List.length_append, length_delimit]
    omega) hE
  have hm : e.2.2.size ≤ (i.2.1.map fun d => d.2.2.size).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem he)
  apply (hm.trans hs).trans
  have := length_frames (afterFrame s)
  omega

-- This construction is used only for existence. The length bound counts at most two
-- orientations per input edge, with each amount bounded by an input capacity.
private theorem writeFlow {s : Bits} (hi : bitDecode s = some i) (hw : WellFormed i)
    {st : Triple} {F : Fin i.1 → Fin i.1 → ℕ} (hf : CommodityFlow i st F) :
    ∃ es : Records, Valid i.2.1 st es ∧ (∀ a b : Fin i.1, amount es a b = F a b) ∧
      (bitEncode es).length ≤ 30 * (s.length + 1) ^ 2 := by
  have hcap (a b : Fin i.1) : F a b ≤ capacity i a b := by
    obtain ⟨_, _, ⟨-, h, -⟩, -⟩ := hf
    exact Nat.cast_le (α := ℝ) |>.mp (h a b)
  let val (p : ℕ × ℕ) := if h : p.1 < i.1 ∧ p.2 < i.1 then F ⟨p.1, h.1⟩ ⟨p.2, h.2⟩ else 0
  let entry (p : ℕ × ℕ) := (p.1, p.2, val p)
  let es := (arcs i).toList.map entry
  have heq (a b : Fin i.1) : amount es a b = F a b := by
    have hsum : amount es a b =
        ∑ p ∈ arcs i, if p = (a.val, b.val) then val p else 0 := by
      unfold amount es
      rw [List.map_map, ← List.sum_toFinset _ (Finset.nodup_toList _), Finset.toList_toFinset]
      apply Finset.sum_congr rfl
      intro p _
      simp [entry, Prod.ext_iff]
    rw [hsum, Finset.sum_ite_eq']
    split
    · simp [val, a.isLt, b.isLt]
    · rename_i hn
      rcases lookup i a b with ⟨-, hz⟩ | ⟨e, he, hj, -⟩
      · exact (Nat.eq_zero_of_le_zero ((hcap a b).trans_eq hz)).symm
      · exact (hn (mem_arcs.mpr ⟨e, he, hj⟩)).elim
  have hs : Supported i.2.1 es := by
    intro e he
    obtain ⟨⟨u, v⟩, huv, rfl⟩ := List.mem_map.mp he
    exact mem_arcs.mp (Finset.mem_toList.mp huv)
  refine ⟨es, ?_, heq, ?_⟩
  · obtain ⟨h₁, h₂, hflow⟩ := hf
    rw [valid_iff hw hs h₁ h₂ (fun a b => by rw [heq]; exact hcap a b), funext fun a =>
      funext (heq a)]
    exact ⟨h₁, h₂, hflow⟩
  · have hn : es.length ≤ 2 * s.length := by
      have he := decoded_list_length_le (decode_pair_fields (decode_pair_fields hi).2).1
      have := length_frames s
      have := length_frames (afterFrame s)
      have hm := List.toFinset_card_le (endpoints i ++ (endpoints i).map Prod.swap)
      simp only [es, List.length_map, Finset.length_toList, arcs]
      apply hm.trans
      simp only [endpoints, List.length_append, List.length_map, ← two_mul]
      apply Nat.mul_le_mul_left
      apply he.trans
      omega
    have hb : ∀ e ∈ es, (bitEncode e).length ≤ 5 * (s.length + 1) + 2 := by
      intro e he
      obtain ⟨⟨u, v⟩, huv, rfl⟩ := List.mem_map.mp he
      obtain ⟨hu, hv, -⟩ := (mem_arcs.mp (Finset.mem_toList.mp huv)).bounds hw
      let a : Fin i.1 := ⟨u, hu⟩
      let b : Fin i.1 := ⟨v, hv⟩
      obtain ⟨hn, hc⟩ := sizes hi a b
      have su := (Nat.size_le_size hu.le).trans hn
      have sv := (Nat.size_le_size hv.le).trans hn
      have sf := (Nat.size_le_size (hcap a b)).trans hc
      have heq' : val (u, v) = F a b := by simp [val, hu, hv, a, b]
      change (delimit (encodeNat u) ++ (delimit (encodeNat v) ++ encodeNat (val (u, v)))).length ≤ _
      simp only [heq', List.length_append, length_delimit, BinaryNatEncoding.length_encodeNat]
      omega
    apply (length_encode_list_le _ es hb).trans
    apply (Nat.mul_le_mul_right _ hn).trans
    nlinarith

private theorem complete {s : Bits} (hi : bitDecode s = some i) (hw : WellFormed i)
    (hf : UndirectedTwoCommodityIntegralFlowFeasible i) :
    ∃ C : Cert, Accepts i C ∧ (bitEncode C).length ≤ 91 * (s.length + 1) ^ 2 := by
  obtain ⟨F, G, joint, hf, hg⟩ := hf
  obtain ⟨L, hl, hL, bl⟩ := writeFlow hi hw hf
  obtain ⟨R, hr, hR, br⟩ := writeFlow hi hw hg
  refine ⟨(L, R), ⟨hw, ?_, hl, hr⟩, ?_⟩
  · intro e he
    obtain ⟨hu, hv, -⟩ := edgeInfo hw he
    let a : Fin i.1 := ⟨e.1, hu⟩
    let b : Fin i.1 := ⟨e.2.1, hv⟩
    have ha := (adj_iff_hits hw a b).mpr ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩
    change amount L a b + amount L b a + amount R a b + amount R b a ≤ e.2.2
    rw [hL, hL, hR, hR, ← capacity_edge hw he]
    exact joint a b ha
  · change (delimit (bitEncode L) ++ bitEncode R).length ≤ _
    rw [List.length_append, length_delimit]
    have : 1 ≤ (s.length + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    omega

/-! ### The bitstring verifier -/

private def verify (t : Bits → Bool) (q : Bits × Bits) : Bool :=
  (bitDecode (α := Input) q.1).isSome && (bitDecode (α := Cert) q.2).isSome &&
    t (delimit q.1 ++ q.2)

private theorem polyVerify {t : Bits → Bool} (ht : IsPolyTime t) : IsPolyTime (verify t) := by
  have hU : IsPolyTime unframeBits := polyBlocks _ _ _
  have hX := polyFirstFrame.comp hU
  have hW := polyAfterFrame.comp hU
  have hT : PolyDecodable Triple := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have hR := polyDecodable_list hT
  have hI : PolyDecodable Input := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod hR (polyDecodable_prod hT hT))
  have hC : PolyDecodable Cert := polyDecodable_prod hR hR
  have h := combine Bool.and (combine Bool.and (hI _ hX) (hC _ hW)) ((polyPack hX hW).comp ht)
  refine polyFromRaw h fun ⟨s, w⟩ => ?_
  have he : bitEncode (s, w) = delimit (bitEncode s) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

/-- **UNDIRECTED TWO-COMMODITY INTEGRAL FLOW belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem undirectedTwoCommodityIntegralFlow_mem_NP :
    undirectedTwoCommodityIntegralFlowDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨t, ht, h⟩ := testsAccepts
  refine ⟨Polynomial.C 91 * (Polynomial.X + 1) ^ 2, verify t, polyVerify ht, fun s => ?_⟩
  cases hi : bitDecode (α := Input) s with
  | none => simp [undirectedTwoCommodityIntegralFlowDec, hi, verify]
  | some i =>
    simp only [undirectedTwoCommodityIntegralFlowDec, hi, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨C, hc, hb⟩ := complete hi hw hf
      have hp := (h _ _ (decodePair hi (bitDecode_bitEncode C))).mpr hc
      exact ⟨bitEncode C, by simpa using hb, by simp [verify, hi, hp]⟩
    · rintro ⟨w, -, hv⟩
      cases hc : bitDecode (α := Cert) w with
      | none => simp [verify, hc] at hv
      | some C =>
        apply sound (C := C)
        exact (h _ _ (decodePair hi hc)).mp (Bool.and_eq_true_iff.mp hv).2

end MetaMathlibExt.Complexity.NPComplete.UndirectedTwoCommodityIntegralFlow

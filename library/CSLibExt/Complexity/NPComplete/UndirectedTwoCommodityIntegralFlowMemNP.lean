/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UndirectedTwoCommodityIntegralFlowDefs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.PolynomialEncoding.DecodedTests
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolyTimeKit.RawFrames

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
open Cslib.Complexity.PolyTimeKit (flatMapFrames_eq polyFlatMapFrames length_bitEncode_list_le)
open Cslib.Complexity.FramedCNF (length_normalizeNat_le normalizeNat_eq_encode_decode)
open DecodedInputTests
open Decoded.Reads (add le)

private abbrev Bits := List Bool
private abbrev Triple := ℕ × ℕ × ℕ
private abbrev Records := List Triple
private abbrev Input := UndirectedTwoCommodityIntegralFlowInstance
private abbrev Cert := Records × Records

/-! ### Collecting summands in a bounded loop -/

variable {α : Type} [BitstringEncoding α]

-- Emit one canonical frame per record, even when the record itself is noncanonical.
private theorem readSelected {l : α → Records} (hl : Reads l) (P : α → Triple → Prop)
    [∀ a e, Decidable (P a e)] (hp : Checks fun a : α × Triple => P a.1 a.2)
    (v : Triple → ℕ) (hv : Reads v) :
    Reads fun a => ((l a).map fun e => if P a e then v e else 0).sum := by
  apply Decoded.Reads.total
  obtain ⟨L, hL, eL⟩ := hl
  obtain ⟨t, ht, et⟩ := Decoded.Tests.pair hp
  obtain ⟨r, hr, er⟩ := hv
  obtain ⟨norm, hn, en⟩ := polyCanonical_nat
  let F (c x : Bits) := delimit (if t (delimit c ++ x) then norm (r x) else [])
  have hF : IsPolyTime fun s => F (firstFrame s) (afterFrame s) :=
    (polyIte ((polyPack polyFirstFrame polyAfterFrame).comp ht)
      ((polyAfterFrame.comp hr).comp hn) (PolyRaw.const []).isPolyTime).comp polyDelimit
  refine ⟨_, polyFlatMapFrames (F := F) polyId hL hF, fun {s a} ha => ?_⟩
  let value (e : Triple) := if P a e then v e else 0
  have step (x e) (hx : bitDecode x = some e) : F s x = delimit (bitEncode (value e)) := by
    simp only [F, et ha hx, en _ _ (er hx), value]
    split <;> rfl
  rw [flatMapFrames_eq (eL ha) (F := F) (G := fun e => delimit (bitEncode (value e))) step]
  simpa only [List.flatMap_def, PolyRaw.encode_list, List.map_map, Function.comp_def] using
    bitDecode_bitEncode ((l a).map value)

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

private theorem readWeights (hl : Reads L) (P : α → Triple → Prop)
    [∀ a e, Decidable (P a e)] (hp : Checks fun a : α × Triple => P a.1 a.2) :
    Reads fun a => ((L a).map fun e => if P a e then e.2.2 else 0).sum :=
  readSelected hl P hp (fun e => e.2.2) Reads.self.snd.snd

private theorem testsMatch (hu : Reads u) (hv : Reads v) :
    Checks fun a : α × Triple => a.2.1 = u a.1 ∧ a.2.2.1 = v a.1 :=
  (Checks.eq Reads.self.snd.fst hu.lift).and (Checks.eq Reads.self.snd.snd.fst hv.lift)

private theorem readAmount (hl : Reads L) (hu : Reads u) (hv : Reads v) :
    Reads fun a => amount (L a) (u a) (v a) :=
  readWeights hl (fun a e => e.1 = u a ∧ e.2.1 = v a) (testsMatch hu hv)

private theorem readInflow (hl : Reads L) (hv : Reads v) : Reads fun a => incoming (L a) (v a) :=
  readWeights hl (fun a e => e.2.1 = v a) (Checks.eq Reads.self.snd.snd.fst hv.lift)

private theorem readOutflow (hl : Reads L) (hv : Reads v) : Reads fun a => outgoing (L a) (v a) :=
  readWeights hl (fun a e => e.1 = v a) (Checks.eq Reads.self.snd.fst hv.lift)

private theorem testsVertexBalanced (hs : Reads st) (hl : Reads L) (hv : Reads v) :
    Checks fun a => VertexBalanced (st a) (L a) (v a) :=
  (Checks.eq hv hs.fst).or ((Checks.eq hv hs.snd.fst).or
    (Checks.eq (readInflow hl hv) (readOutflow hl hv)))

private theorem testsSupported (hE : Reads E) (hl : Reads L) :
    Checks fun a => Supported (E a) (L a) := by
  apply Checks.all hl
  apply Checks.any hE.lift
  exact (testsMatch Reads.self.snd.fst Reads.self.snd.snd.fst).or
    (testsMatch Reads.self.snd.snd.fst Reads.self.snd.fst)

private theorem testsValid (hE : Reads E) (hs : Reads st) (hl : Reads L) :
    Checks fun a => Valid (E a) (st a) (L a) := by
  refine (testsSupported hE hl).and (Checks.and
    (le (add hs.snd.snd (readOutflow hl hs.snd.fst)) (readInflow hl hs.snd.fst)) ?_)
  apply Checks.all hl
  exact (testsVertexBalanced hs.lift hl.lift Reads.self.snd.fst).and
    (testsVertexBalanced hs.lift hl.lift Reads.self.snd.snd.fst)

private theorem count_key (es : Records) (a b : ℕ) :
    (es.map key).count (a, b) =
      (es.map fun e => if e.1 = a ∧ e.2.1 = b then 1 else 0).sum := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [List.count_cons, ih, key, add_comm]

-- Unlike the flow lists, the instance must not repeat an endpoint pair. Count occurrences
-- of each listed key by summing one for every match; reversed pairs are checked separately.
private theorem testsNodup (hE : Reads E) : Checks fun a => ((E a).map key).Nodup := by
  have hiff (es : Records) : (es.map key).Nodup ↔ ∀ e ∈ es,
      (es.map fun d => if d.1 = e.1 ∧ d.2.1 = e.2.1 then 1 else 0).sum ≤ 1 := by
    simp only [← count_key, List.nodup_iff_count_le_one]
    refine ⟨fun h e _ => h _, fun h p => ?_⟩
    by_cases hp : p ∈ es.map key
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
      exact h e he
    · simp [List.count_eq_zero_of_not_mem hp]
  simp only [hiff]
  apply Checks.all hE
  exact le (readSelected (hE.lift (γ := Triple)) (fun a d => d.1 = a.2.1 ∧ d.2.1 = a.2.2.1)
    (testsMatch Reads.self.snd.fst Reads.self.snd.snd.fst) (fun _ => 1) (Reads.const 1))
    (Reads.const 1)

private theorem testsBounds (hs : Reads st) (hu : Reads u) :
    Checks fun a => (st a).1 < u a ∧ (st a).2.1 < u a ∧ 0 < (st a).2.2 :=
  (Checks.lt hs.fst hu).and ((Checks.lt hs.snd.fst hu).and (Checks.lt (Reads.const 0) hs.snd.snd))

private theorem testsWellFormed {i : α → Input} (hi : Reads i) :
    Checks fun a => WellFormed (i a) := by
  have hE := hi.snd.fst
  have he : Checks fun a => ∀ e ∈ (i a).2.1, e.1 < (i a).1 ∧ e.2.1 < (i a).1 ∧
      e.1 ≠ e.2.1 ∧ ∀ d ∈ (i a).2.1, ¬ (d.1 = e.2.1 ∧ d.2.1 = e.1) := by
    apply Checks.all hE
    have e := (Reads.self (α := α × Triple)).snd
    refine (Checks.lt e.fst hi.fst.lift).and ((Checks.lt e.snd.fst hi.fst.lift).and
      ((Checks.eq e.fst e.snd.fst).not.and ?_))
    apply Checks.all hE.lift
    exact (testsMatch e.snd.fst e.fst).not
  have hp := Checks.all hE (p := fun _ e => 0 < e.2.2)
    (Checks.lt (Reads.const 0) Reads.self.snd.snd.snd)
  have h := ((testsNodup hE).and he).and (hp.and
    ((testsBounds hi.snd.snd.fst hi.fst).and (testsBounds hi.snd.snd.snd hi.fst)))
  simp only [WellFormed, endpoints, List.forall_mem_map]
  simpa only [List.mem_map, not_exists, not_and, Prod.mk.injEq] using! h

private theorem testsAccepts : Checks fun a : Input × Cert => Accepts a.1 a.2 := by
  have hi : Reads fun a : Input × Cert => a.1 := Reads.self.fst
  have hc : Reads fun a : Input × Cert => a.2 := Reads.self.snd
  refine (testsWellFormed hi).and (Checks.and ?_
    ((testsValid hi.snd.fst hi.snd.snd.fst hc.fst).and
      (testsValid hi.snd.fst hi.snd.snd.snd hc.snd)))
  apply Checks.all hi.snd.fst
  have e := (Reads.self (α := (Input × Cert) × Triple)).snd
  have hL := add (readAmount hc.fst.lift e.fst e.snd.fst) (readAmount hc.fst.lift e.snd.fst e.fst)
  exact le (add (add hL (readAmount hc.snd.lift e.fst e.snd.fst))
    (readAmount hc.snd.lift e.snd.fst e.fst)) e.snd.snd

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

private def arcs (i : Input) : Finset (ℕ × ℕ) :=
  (endpoints i ++ (endpoints i).map Prod.swap).toFinset

private theorem mem_arcs : (x, y) ∈ arcs i ↔ Hits i x y := by
  rw [hits_iff]
  simp [arcs]

private theorem sizes {s : Bits} (hi : bitDecode s = some i) (a b : Fin i.1) :
    i.1.size ≤ s.length + 1 ∧ (capacity i a b).size ≤ s.length + 1 := by
  have hn := length_normalizeNat_le (firstFrame s)
  rw [normalizeNat_eq_encode_decode, BinaryNatEncoding.length_encodeNat,
    Option.some.inj (decode_pair_fields hi).1] at hn
  have := length_frames s
  refine ⟨by omega, ?_⟩
  rcases lookup i a b with ⟨-, hz⟩ | ⟨e, he, -, hc⟩
  · simp [hz]
  rw [hc]
  have hE := (decode_pair_fields (decode_pair_fields hi).2).1
  have hs := sum_le_of_decode (fun d : Triple => d.2.2.size) (fun q d hd => by
    have hh := length_normalizeNat_le (afterFrame (afterFrame q))
    rw [normalizeNat_eq_encode_decode, BinaryNatEncoding.length_encodeNat,
      Option.some.inj (decode_pair_fields (decode_pair_fields hd).2).2] at hh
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
    apply (length_bitEncode_list_le hb).trans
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

/-- **UNDIRECTED TWO-COMMODITY INTEGRAL FLOW belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem undirectedTwoCommodityIntegralFlow_mem_NP :
    undirectedTwoCommodityIntegralFlowDec ∈ Cslib.Complexity.NP := by
  classical
  have hT : PolyDecodable Triple := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have hR := polyDecodable_list hT
  have hI : PolyDecodable Input := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod hR (polyDecodable_prod hT hT))
  have hC : PolyDecodable Cert := polyDecodable_prod hR hR
  refine mem_NP_of_checks (check := Accepts) (good := fun i => WellFormed i ∧
      UndirectedTwoCommodityIntegralFlowFeasible i)
    hI hC (Polynomial.C 91 * (Polynomial.X + 1) ^ 2) (fun s => ?_)
    testsAccepts (fun _ _ h => sound h) (fun s i hi h => ?_)
  · cases hi : bitDecode (α := Input) s <;> simp [undirectedTwoCommodityIntegralFlowDec, hi]
  · simpa using complete hi h.1 h.2

end MetaMathlibExt.Complexity.NPComplete.UndirectedTwoCommodityIntegralFlow

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.DirectedTwoCommodityIntegralFlowUnitCapacityDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# Unit-capacity directed two-commodity integral flow belongs to NP

A yes-instance has a certificate made of two sublists of the arc records. Each selects,
by endpoints, the arcs carrying a unit of one commodity. The verifier counts selected **input**
arcs, so redundant certificate records cannot increase the flow. It checks conservation only
at endpoints: the binary vertex count need not be polynomial in the input length.

A tally scans the list of records, pushing or popping one bit for each match. For the sink,
count incoming units up and outgoing units down. The truncated difference suffices because
both demands are positive. The same tally detects repeated input arcs by decoded endpoints.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DirectedTwoCommodityIntegralFlowUnitCapacity

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.DirectedTwoCommodityIntegralFlow
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Inst := DirectedTwoCommodityIntegralFlowInstance
private abbrev Edge := ℕ × ℕ
private abbrev Triple := ℕ × ℕ × ℕ
private abbrev Bits := List Bool
private abbrev Cert := List Triple × List Triple

private def ends (a : Triple) : Edge := (a.1, a.2.1)

/-! ### Flow as counts of marked arcs -/

private def marked (E C : List Edge) (u v : ℕ) : ℕ :=
  if (u, v) ∈ E ∧ (u, v) ∈ C then 1 else 0

private def flow (i : Inst) (C : List Edge) (u v : Fin i.1) : ℕ :=
  marked (arcs i) C u v

private def degree (E C : List Edge) (coord : Edge → ℕ) (v : ℕ) :=
  E.countP fun e => decide (coord e = v ∧ e ∈ C)

private def balanced (E C : List Edge) (st : Triple) (v : ℕ) : Prop :=
  v = st.1 ∨ v = st.2.1 ∨ degree E C Prod.snd v = degree E C Prod.fst v

private def passes (E C : List Edge) (st : Triple) : Prop :=
  (∀ e ∈ E, balanced E C st e.1 ∧ balanced E C st e.2) ∧
    st.2.2 ≤ degree E C Prod.snd st.2.1 - degree E C Prod.fst st.2.1

private theorem cap_eq {i : Inst} (hw : UnitWellFormed i) (u v : ℕ) :
    capacity i u v = if (u, v) ∈ arcs i then 1 else 0 := by
  unfold capacity
  cases h : i.2.1.find? (fun a => decide (a.1 = u ∧ a.2.1 = v)) with
  | none =>
    have hn : (u, v) ∉ arcs i := by
      intro hm
      obtain ⟨a, ha, he⟩ := List.mem_map.mp hm
      exact List.find?_eq_none.mp h a ha (decide_eq_true (Prod.mk.inj he))
    simp [hn]
  | some a =>
    have ha := List.mem_of_find?_eq_some h
    have he := List.find?_some h
    simp only [decide_eq_true_eq] at he
    have hm : (u, v) ∈ arcs i := List.mem_map.mpr ⟨a, ha, Prod.ext he.1 he.2⟩
    simp [hm, hw.2.1 a ha]

-- For a fixed vertex, the other endpoint indexes the incident arcs injectively.
private theorem count_incident {n : ℕ} (key : ℕ → Edge) (idx : Edge → ℕ)
    (hk : ∀ u, idx (key u) = u) (p : Edge → Bool) (E : List Edge) (hd : E.Nodup)
    (hr : ∀ e ∈ E, p e → idx e < n ∧ key (idx e) = e) :
    E.countP p = ∑ u : Fin n, if key u ∈ E ∧ p (key u) then 1 else 0 := by
  induction E with
  | nil => simp
  | cons a E ih =>
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp hd
    rw [List.countP_cons, ih ht (fun e he => hr e (List.mem_cons_of_mem _ he))]
    by_cases hp : p a
    · obtain ⟨hb, he⟩ := hr a (by simp) hp
      let j : Fin n := ⟨idx a, hb⟩
      have one : (1 : ℕ) = ∑ u : Fin n, if u = j then 1 else 0 := by simp
      rw [ite_eq_left hp, one, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hu : u = j
      · subst u; simp [j, he, ha, hp]
      · have hne : key u ≠ a := fun h => hu (Fin.ext ((hk u).symm.trans (congrArg idx h)))
        simp [hu, hne]
    · rw [ite_eq_right hp, Nat.add_zero]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hu : key u = a <;> simp [hu, hp]

private theorem degrees {i : Inst} (hw : UnitWellFormed i) (C : List Edge) (v : Fin i.1) :
    (∑ u, (flow i C u v : ℝ)) = degree (arcs i) C Prod.snd v ∧
    (∑ u, (flow i C v u : ℝ)) = degree (arcs i) C Prod.fst v := by
  have hd := hw.1.1.1
  have hr := hw.1.1.2
  constructor
  · unfold degree
    rw [count_incident (n := i.1) (fun u => (u, v)) Prod.fst (fun _ => rfl) _ _ hd
      (fun e he hp => ⟨(hr e he).1, Prod.ext rfl (of_decide_eq_true hp).1.symm⟩)]
    simp [flow, marked]
  · unfold degree
    rw [count_incident (n := i.1) (fun u => (v, u)) Prod.snd (fun _ => rfl) _ _ hd
      (fun e he hp => ⟨(hr e he).2.1, Prod.ext (of_decide_eq_true hp).1.symm rfl⟩)]
    simp [flow, marked]

private theorem passes_iff {i : Inst} (hw : UnitWellFormed i) (C : List Edge) (st : Triple)
    (hs : st.1 < i.1) (ht : st.2.1 < i.1) (hp : 0 < st.2.2) :
    passes (arcs i) C st ↔ CommodityFlow i st (flow i C) := by
  have sink : ((st.2.2 : ℝ) ≤ (∑ u, (flow i C u ⟨st.2.1, ht⟩ : ℝ)) -
      ∑ u, (flow i C ⟨st.2.1, ht⟩ u : ℝ)) ↔
      st.2.2 ≤ degree (arcs i) C Prod.snd st.2.1 - degree (arcs i) C Prod.fst st.2.1 := by
    rw [(degrees hw C _).1, (degrees hw C _).2, le_sub_iff_add_le]
    norm_cast
    dsimp only
    omega
  constructor
  · rintro ⟨hc, hq⟩
    refine ⟨hs, ht, ⟨fun _ _ => by positivity, ?_, ?_⟩, sink.mpr hq⟩
    · intro u v
      dsimp only
      rw [cap_eq hw]
      unfold flow marked
      split_ifs <;> norm_num
      tauto
    · intro v hvs hvt
      have hb : balanced (arcs i) C st v := by
        by_cases h : ∃ e ∈ arcs i, e.1 = v ∨ e.2 = v
        · obtain ⟨e, he, heq | heq⟩ := h
          · exact heq ▸ (hc e he).1
          · exact heq ▸ (hc e he).2
        · push Not at h
          refine Or.inr (Or.inr ?_)
          unfold degree
          rw [List.countP_eq_zero.mpr (fun e he h' => (h e he).2 (of_decide_eq_true h').1),
            List.countP_eq_zero.mpr (fun e he h' => (h e he).1 (of_decide_eq_true h').1)]
      rw [(degrees hw C v).1, (degrees hw C v).2]
      exact congrArg Nat.cast ((hb.resolve_left (fun h => hvs (Fin.ext h))).resolve_left
        (fun h => hvt (Fin.ext h)))
  · rintro ⟨_, _, ⟨_, _, hc⟩, hq⟩
    have hb (v : ℕ) (hv : v < i.1) : balanced (arcs i) C st v := by
      by_cases h : v = st.1
      · exact .inl h
      by_cases h' : v = st.2.1
      · exact .inr (.inl h')
      have he := hc ⟨v, hv⟩ (fun e => h (congrArg Fin.val e)) (fun e => h' (congrArg Fin.val e))
      rw [(degrees hw C _).1, (degrees hw C _).2] at he
      exact .inr (.inr (Nat.cast_injective (R := ℝ) he))
    exact ⟨fun e he => ⟨hb _ (hw.1.1.2 e he).1, hb _ (hw.1.1.2 e he).2.1⟩, sink.mp hq⟩

private def check (i : Inst) (c : Cert) : Prop :=
  UnitWellFormed i ∧
  (∀ e ∈ arcs i, ¬(e ∈ c.1.map ends ∧ e ∈ c.2.map ends)) ∧
  passes (arcs i) (c.1.map ends) i.2.2.1 ∧ passes (arcs i) (c.2.map ends) i.2.2.2

private theorem check_iff {i : Inst} (hw : UnitWellFormed i) (c : Cert) :
    check i c ↔ (∀ u v, flow i (c.1.map ends) u v + flow i (c.2.map ends) u v ≤ capacity i u v) ∧
      CommodityFlow i i.2.2.1 (flow i (c.1.map ends)) ∧
      CommodityFlow i i.2.2.2 (flow i (c.2.map ends)) := by
  obtain ⟨hs, ht, hp⟩ := hw.1.2.2.1
  obtain ⟨hs', ht', hp'⟩ := hw.1.2.2.2
  rw [check, and_iff_right hw, passes_iff hw _ _ hs ht hp, passes_iff hw _ _ hs' ht' hp']
  refine and_congr_left' ⟨?_, ?_⟩
  · intro h u v
    rw [cap_eq hw]
    unfold flow marked
    by_cases he : (u.val, v.val) ∈ arcs i
    · have := h _ he
      simp only [he, true_and, ite_true]
      split_ifs <;> first | decide | tauto
    · simp [he]
  · rintro h e he ⟨h₁, h₂⟩
    have hl := h ⟨e.1, (hw.1.1.2 e he).1⟩ ⟨e.2, (hw.1.1.2 e he).2.1⟩
    simp [flow, marked, cap_eq hw, he, h₁, h₂] at hl

private def used {i : Inst} (f : Fin i.1 → Fin i.1 → ℕ) (a : Triple) : Bool :=
  if hu : a.1 < i.1 then
    if hv : a.2.1 < i.1 then decide (f ⟨a.1, hu⟩ ⟨a.2.1, hv⟩ = 1) else false
  else false

private theorem recover {i : Inst} (hw : UnitWellFormed i) (f : Fin i.1 → Fin i.1 → ℕ)
    (hf : ∀ u v, f u v ≤ capacity i u v) :
    flow i ((i.2.1.filter (used (i := i) f)).map ends) = f := by
  funext u v
  have h := hf u v
  rw [cap_eq hw] at h
  unfold flow marked
  by_cases he : (u.val, v.val) ∈ arcs i
  · rw [ite_eq_left he] at h
    have hm : (u.val, v.val) ∈ (i.2.1.filter (used (i := i) f)).map ends ↔ f u v = 1 := by
      constructor
      · intro ha
        obtain ⟨⟨x, y, z⟩, ha, hxy⟩ := List.mem_map.mp ha
        simp only [ends, Prod.mk.injEq] at hxy
        obtain ⟨rfl, rfl⟩ := hxy
        simpa [used, u.isLt, v.isLt] using (List.mem_filter.mp ha).2
      · intro h1
        obtain ⟨⟨x, y, z⟩, ha, hxy⟩ := List.mem_map.mp he
        simp only [Prod.mk.injEq] at hxy
        obtain ⟨rfl, rfl⟩ := hxy
        exact List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨ha, by simp [used, h1]⟩, rfl⟩
    simp only [hm, he, true_and]
    split <;> omega
  · simp only [he, false_and, ite_false] at h ⊢
    omega

/-! ### Unary tallies over raw frames -/

-- Each hit pushes a zero bit, or pops one when counting down. A zero bit is
-- also one complete empty frame, so the result works with the frame comparisons.
private def tick (down : Bool) (p : Bits → Bits → Bool) (s : Bits) : Bits :=
  let c := firstFrame s
  let xs := firstFrame (afterFrame s)
  let a := afterFrame (afterFrame s)
  delimit c ++ (delimit (afterFrame xs) ++
    if !xs.isEmpty && p c (firstFrame xs) then (if down then a.tail else false :: a) else a)

private def tally (down : Bool) (p : Bits → Bits → Bool) (c xs a : Bits) : Bits :=
  let s := delimit c ++ (delimit xs ++ a)
  afterFrame (afterFrame ((tick down p)^[ (bitEncode s).length + 1 ] s))

private theorem polyTally (down : Bool) {p : Bits → Bits → Bool}
    (hp : IsPolyTime fun s => p (firstFrame s) (afterFrame s)) {c xs a : Bits → Bits}
    (hc : IsPolyTime c) (hxs : IsPolyTime xs) (ha : IsPolyTime a) :
    IsPolyTime fun s => tally down p (c s) (xs s) (a s) := by
  have hstep : IsPolyTime (tick down p) := by
    have hx := polyAfterFrame.comp polyFirstFrame
    have hz := polyAfterFrame.comp polyAfterFrame
    have ht : IsPolyTime fun s => p (firstFrame s) (firstFrame (firstFrame (afterFrame s))) := by
      simpa only [Function.comp_def, firstFrame_delimit, afterFrame_delimit] using
        (polyPack polyFirstFrame (hx.comp polyFirstFrame)).comp hp
    have hu : IsPolyTime fun s => if down then (afterFrame (afterFrame s)).tail
        else false :: afterFrame (afterFrame s) := by
      cases down
      · exact polyAppend (polyConst [false]) hz
      · exact hz.comp polyTail
    exact polyPack polyFirstFrame (polyPack (hx.comp polyAfterFrame)
      (polyIte (combine Bool.and (polyNotB (hx.comp polyIsEmpty)) ht) hu hz))
  have hit := hstep.iterate 9 (fun s => by
    have := length_frames s
    have := length_frames (afterFrame s)
    have := length_afterFrame_le (firstFrame (afterFrame s))
    rw [length_bitEncode_bits, length_bitEncode_bits]
    simp only [tick, List.length_append, length_delimit]
    split_ifs <;> first | omega | simp only [List.length_tail, List.length_cons]; omega)
  exact (((polyPack hc (polyPack hxs ha)).comp hit).comp polyAfterFrame).comp polyAfterFrame

private def unary (n : ℕ) : Bits := List.replicate n false

private theorem tally_eq (down : Bool) {p : Bits → Bits → Bool} {q : Triple → Bool}
    {c xs : Bits} {A : List Triple} (hx : bitDecode xs = some A)
    (hp : ∀ b a, bitDecode b = some a → p c b = q a) (m : ℕ) :
    tally down p c xs (unary m) = unary (if down then m - A.countP q else m + A.countP q) := by
  change (undelimitBlocks xs).bind (List.mapM bitDecode) = some A at hx
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hx
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  let state (bs : List Bits) (m : ℕ) := delimit c ++ (delimit (bs.map delimit).flatten ++ unary m)
  have loop (bs : List Bits) (A : List Triple)
      (hf : List.Forall₂ (fun b a => bitDecode b = some a) bs A) (m k : ℕ) (hk : bs.length ≤ k) :
      (tick down p)^[k] (state bs m) =
        state [] (if down then m - A.countP q else m + A.countP q) := by
    induction hf generalizing m k with
    | nil =>
      simp only [List.countP_nil, Nat.sub_zero, Nat.add_zero, ite_self]
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih (by simp)]
        simp [state, tick]
    | @cons b a bs as h _ ih =>
      cases k with
      | zero => simp at hk
      | succ k =>
        have hne : (delimit b ++ (bs.map delimit).flatten).isEmpty = false := by
          cases b <;> simp [delimit]
        have step : tick down p (state (b :: bs) m) = state bs
            (if q a then (if down then m - 1 else m + 1) else m) := by
          simp only [tick, state, firstFrame_delimit, afterFrame_delimit, List.map_cons,
            List.flatten_cons, hne, Bool.not_false, Bool.true_and, hp b a h]
          cases q a <;> cases down <;> simp [unary, List.replicate_succ]
        rw [Function.iterate_succ_apply, step, ih _ k (by simpa using hk), List.countP_cons]
        congr 1
        cases down <;> cases q a <;> simp <;> omega
  have hk : bs.length ≤ (bitEncode (delimit c ++ (delimit xs ++ unary m))).length + 1 := by
    have := blocks_length_le hb
    simp only [length_bitEncode_bits, List.length_append, length_delimit]
    omega
  unfold tally
  rw [blocks_decode_sound hb] at hk ⊢
  dsimp only
  rw [loop bs A hf m _ hk]
  simp [state]

private theorem unary_blocks (n : ℕ) : undelimitBlocks (unary n) = some (List.replicate n []) := by
  have h : ((List.replicate n ([] : Bits)).map delimit).flatten = unary n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ, List.map_cons, List.flatten_cons, ih]
      simp [delimit, unary, List.replicate_succ]
  rw [← h, undelimitBlocks_flatten_delimit]

/-! ### The verifier on bitstrings -/

private def mid (a : Bits) := firstFrame (afterFrame a)
private def lastField (a : Bits) := afterFrame (afterFrame a)
private def pack (a b : Bits) := delimit a ++ b

private def same (a b : Bits) :=
  decide (decodeNat (firstFrame b) = decodeNat (firstFrame a)) &&
  decide (decodeNat (mid b) = decodeNat (mid a))

private def incident (coord : Bits → Bits) (c a : Bits) :=
  decide (decodeNat (coord a) = decodeNat (firstFrame c)) && anyF same a (afterFrame c)

private def balanceRaw (E C st v : Bits) :=
  decide (decodeNat v = decodeNat (firstFrame st)) || decide (decodeNat v = decodeNat (mid st)) ||
    all2 (fun _ _ _ => true) [] (tally false (incident mid) (pack v C) E (unary 0))
      (tally false (incident firstFrame) (pack v C) E (unary 0))

private def bothEnds (c a : Bits) :=
  balanceRaw (firstFrame c) (mid c) (lastField c) (firstFrame a) &&
  balanceRaw (firstFrame c) (mid c) (lastField c) (mid a)

private def passRaw (E C st : Bits) :=
  let ctx := pack (mid st) C
  let incoming := tally false (incident mid) ctx E (unary 0)
  allF bothEnds (pack E (pack C st)) E &&
    frameLt (lastField st) (false :: tally true (incident firstFrame) ctx E incoming)

private def arcRaw (n a : Bits) :=
  decide (decodeNat (firstFrame a) < decodeNat n) && decide (decodeNat (mid a) < decodeNat n) &&
    !decide (decodeNat (firstFrame a) = decodeNat (mid a))

private def terminalRaw (n st : Bits) :=
  decide (decodeNat (firstFrame st) < decodeNat n) && decide (decodeNat (mid st) < decodeNat n) &&
    decide (decodeNat [] < decodeNat (lastField st))

private def one (a : Bits) := decide (decodeNat a = decodeNat [true])

private def wfRaw (n E s t : Bits) :=
  allF (fun es a => frameCountEq [true] (tally false same a es [])) E E &&
  allF arcRaw n E && allF (fun _ a => one (lastField a)) [] E &&
  terminalRaw n s && terminalRaw n t && one (lastField s)

private def checkRaw (x w : Bits) :=
  let E := mid x
  let s := firstFrame (lastField x)
  let t := afterFrame (lastField x)
  wfRaw (firstFrame x) E s t &&
    !(anyF (fun c a => anyF same a (firstFrame c) && anyF same a (afterFrame c)) w E) &&
    passRaw E (firstFrame w) s && passRaw E (afterFrame w) t

private def verify (z : Bits × Bits) :=
  (bitDecode (α := Inst) z.1).isSome && (bitDecode (α := Cert) z.2).isSome && checkRaw z.1 z.2

private theorem fields {b : Bits} {a : Triple} (h : bitDecode b = some a) :
    decodeNat (firstFrame b) = a.1 ∧ decodeNat (mid b) = a.2.1 ∧
      decodeNat (lastField b) = a.2.2 := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields h
  obtain ⟨h₃, h₄⟩ := decode_pair_fields h₂
  exact ⟨Option.some.inj h₁, Option.some.inj h₃, Option.some.inj h₄⟩

private theorem same_eq {b d : Bits} {a e : Triple} (hb : bitDecode b = some a)
    (hd : bitDecode d = some e) : same b d = (ends e == ends a) := by
  rw [Bool.eq_iff_iff]
  simp [same, (fields hb).1, (fields hb).2.1, (fields hd).1, (fields hd).2.1, ends]

private theorem selected {b w : Bits} {a : Triple} {C : List Triple}
    (hb : bitDecode b = some a) (hw : bitDecode w = some C) :
    anyF same b w = decide (ends a ∈ C.map ends) := by
  rw [anyF_decode (Q := fun e => ends e == ends a) hw (fun _ _ h => same_eq hb h), Bool.eq_iff_iff]
  simp [List.mem_map]

private theorem incident_eq (down : Bool) {v E C : Bits} {A B : List Triple}
    (he : bitDecode E = some A) (hc : bitDecode C = some B) (f : Bits → Bits) (g : Edge → ℕ)
    (hfg : ∀ b (a : Triple), bitDecode b = some a → decodeNat (f b) = g (ends a)) (m : ℕ) :
    tally down (incident f) (pack v C) E (unary m) =
      unary (if down then m - degree (A.map ends) (B.map ends) g (decodeNat v)
        else m + degree (A.map ends) (B.map ends) g (decodeNat v)) := by
  simp only [degree, List.countP_map]
  apply tally_eq down he
  intro b a h
  simp [incident, pack, hfg b a h, selected h hc]

private theorem balance_eq {v E C st : Bits} {A B : List Triple} {s : Triple}
    (he : bitDecode E = some A) (hc : bitDecode C = some B) (hs : bitDecode st = some s) :
    balanceRaw E C st v = true ↔ balanced (A.map ends) (B.map ends) s (decodeNat v) := by
  have h₁ := incident_eq false (v := v) he hc mid Prod.snd (fun _ _ h => (fields h).2.1) 0
  have h₂ := incident_eq false (v := v) he hc firstFrame Prod.fst (fun _ _ h => (fields h).1) 0
  unfold balanceRaw
  rw [h₁, h₂]
  simp [all2, unary_blocks, (fields hs).1, (fields hs).2.1, balanced, or_assoc]

private theorem pass_eq {E C st : Bits} {A B : List Triple} {s : Triple}
    (he : bitDecode E = some A) (hc : bitDecode C = some B) (hs : bitDecode st = some s) :
    passRaw E C st = true ↔ passes (A.map ends) (B.map ends) s := by
  classical
  have hb : allF bothEnds (pack E (pack C st)) E =
      A.all (fun a => decide (balanced (A.map ends) (B.map ends) s a.1 ∧
        balanced (A.map ends) (B.map ends) s a.2.1)) := by
    apply allF_decode he
    intro b a ha
    simp only [bothEnds, mid, lastField, pack, firstFrame_delimit, afterFrame_delimit]
    have hmid : decodeNat (firstFrame (afterFrame b)) = a.2.1 := (fields ha).2.1
    rw [Bool.eq_iff_iff, Bool.and_eq_true, balance_eq he hc hs, balance_eq he hc hs,
      (fields ha).1, hmid, decide_eq_true_eq]
  have hi := incident_eq false (v := mid st) he hc mid Prod.snd (fun _ _ h => (fields h).2.1) 0
  have ho := incident_eq true (v := mid st) he hc firstFrame Prod.fst (fun _ _ h => (fields h).1)
  have hl (n : ℕ) : false :: unary n = unary (n + 1) := List.replicate_succ.symm
  unfold passRaw
  dsimp only
  rw [hb, hi, ho, hl]
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, frameLt, unary_blocks,
    List.length_replicate, (fields hs).2.1, (fields hs).2.2, Nat.lt_succ_iff, passes,
    List.forall_mem_map, ends, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]

private theorem wf_eq {n E s t : Bits} {i : Inst} (hn : decodeNat n = i.1)
    (he : bitDecode E = some i.2.1) (hs : bitDecode s = some i.2.2.1)
    (ht : bitDecode t = some i.2.2.2) : wfRaw n E s t = true ↔ UnitWellFormed i := by
  have hd : allF (fun es a => frameCountEq [true] (tally false same a es [])) E E =
      i.2.1.all (fun a => decide ((arcs i).count (ends a) = 1)) := by
    apply allF_decode he
    intro b a ha
    have h := tally_eq false (p := same) (c := b) (q := fun e => ends e == ends a) he
      (fun _ _ h' => same_eq ha h') 0
    change frameCountEq [true] (tally false same b E (unary 0)) = _
    rw [h]
    simp only [frameCountEq, unary_blocks, List.length_replicate, List.count_eq_countP,
      arcs, List.countP_map, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    rfl
  have ha : allF arcRaw n E = i.2.1.all (fun a => decide (a.1 < i.1 ∧ a.2.1 < i.1 ∧
      a.1 ≠ a.2.1)) := by
    apply allF_decode he
    intro b a h
    rw [Bool.eq_iff_iff]
    simp [arcRaw, (fields h).1, (fields h).2.1, hn, and_assoc]
  have hu : allF (fun _ a => one (lastField a)) [] E = i.2.1.all (fun a => decide (a.2.2 = 1)) := by
    apply allF_decode he
    intro b a h
    rw [one, (fields h).2.2]
    rfl
  have h₁ : decodeNat [true] = 1 := rfl
  have h₀ : decodeNat [] = 0 := rfl
  unfold wfRaw
  rw [hd, ha, hu]
  simp only [terminalRaw, one, hn, (fields hs).1, (fields hs).2.1, (fields hs).2.2,
    (fields ht).1, (fields ht).2.1, (fields ht).2.2, h₁, h₀, Bool.and_eq_true,
    List.all_eq_true, decide_eq_true_eq, UnitWellFormed, WellFormed, List.nodup_iff_count_eq_one]
  have pos (h : ∀ a ∈ i.2.1, a.2.2 = 1) (a : Triple) (ha : a ∈ i.2.1) : 0 < a.2.2 := by
    rw [h a ha]; decide
  change _ ↔ (((∀ a ∈ i.2.1.map ends, (arcs i).count a = 1) ∧
    (∀ a ∈ i.2.1.map ends, a.1 < i.1 ∧ a.2 < i.1 ∧ a.1 ≠ a.2)) ∧ _) ∧ _
  rw [List.forall_mem_map, List.forall_mem_map]
  simp only [ends]
  tauto

private theorem verify_iff {x w : Bits} {i : Inst} {c : Cert} (hx : bitDecode x = some i)
    (hw : bitDecode w = some c) : verify (x, w) = true ↔ check i c := by
  obtain ⟨hn, hr⟩ := decode_pair_fields hx
  obtain ⟨he, ht⟩ := decode_pair_fields hr
  obtain ⟨hs, ht'⟩ := decode_pair_fields ht
  obtain ⟨hf, hg⟩ := decode_pair_fields hw
  have hj : anyF (fun z a => anyF same a (firstFrame z) && anyF same a (afterFrame z)) w
      (mid x) = i.2.1.any (fun a => decide (ends a ∈ c.1.map ends ∧ ends a ∈ c.2.map ends)) := by
    apply anyF_decode he
    intro b a h
    simp [selected h hf, selected h hg]
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, checkRaw, hj, Bool.and_eq_true]
  unfold mid lastField
  rw [wf_eq (i := i) (Option.some.inj hn) he hs ht', pass_eq he hf hs, pass_eq he hg ht']
  have e : arcs i = i.2.1.map ends := rfl
  simp only [check, e, and_assoc, Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq,
    List.forall_mem_map]

/-! ### Running time -/

private theorem polySame : IsPolyTime fun s => same (firstFrame s) (afterFrame s) := by
  have hm : IsPolyTime mid := polyAfterFrame.comp polyFirstFrame
  exact combine Bool.and (polyNatEq hm (polyFirstFrame.comp polyFirstFrame))
    (polyNatEq (polyAfterFrame.comp hm) (polyFirstFrame.comp hm))

private theorem polyIncident {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime fun s => incident f (firstFrame s) (afterFrame s) :=
  combine Bool.and (polyNatEq (polyAfterFrame.comp hf) (polyFirstFrame.comp polyFirstFrame))
    (polyAnyF polySame polyAfterFrame (polyFirstFrame.comp polyAfterFrame))

private theorem polyBalance {E C st v : Bits → Bits}
    (he : IsPolyTime E) (hc : IsPolyTime C) (hs : IsPolyTime st) (hv : IsPolyTime v) :
    IsPolyTime fun s => balanceRaw (E s) (C s) (st s) (v s) := by
  have hm : IsPolyTime mid := polyAfterFrame.comp polyFirstFrame
  have hctx := polyPack hv hc
  have hi := polyTally false (polyIncident hm) hctx he (polyConst [])
  have ho := polyTally false (polyIncident polyFirstFrame) hctx he (polyConst [])
  have ht : IsPolyTime fun _ : Bits => true := polyHead (polyConst [true])
  exact combine Bool.or (combine Bool.or (polyNatEq hv (hs.comp polyFirstFrame))
    (polyNatEq hv (hs.comp hm))) (polyAll2 (P := fun _ _ _ => true) ht (polyConst []) hi ho)

private theorem polyPass {E C st : Bits → Bits}
    (he : IsPolyTime E) (hc : IsPolyTime C) (hs : IsPolyTime st) :
    IsPolyTime fun s => passRaw (E s) (C s) (st s) := by
  have hm : IsPolyTime mid := polyAfterFrame.comp polyFirstFrame
  have hl : IsPolyTime lastField := polyAfterFrame.comp polyAfterFrame
  have hb : IsPolyTime fun s => bothEnds (firstFrame s) (afterFrame s) := by
    have h {v : Bits → Bits} (hv : IsPolyTime v) :=
      polyBalance (polyFirstFrame.comp polyFirstFrame) (polyFirstFrame.comp hm)
        (polyFirstFrame.comp hl) hv
    exact combine Bool.and (h hm) (h (polyAfterFrame.comp hm))
  have hctx := polyPack (hs.comp hm) hc
  have hi := polyTally false (polyIncident hm) hctx he (polyConst [])
  have hd := polyTally true (polyIncident polyFirstFrame) hctx he hi
  exact combine Bool.and (polyAllF hb (polyPack he (polyPack hc hs)) he)
    (polyFrameLt (hs.comp hl) (polyAppend (polyConst [false]) hd))

private theorem polyWF {n E s t : Bits → Bits} (hn : IsPolyTime n) (he : IsPolyTime E)
    (hs : IsPolyTime s) (ht : IsPolyTime t) :
    IsPolyTime fun z => wfRaw (n z) (E z) (s z) (t z) := by
  have hf := polyFirstFrame
  have ha := polyAfterFrame
  have hm : IsPolyTime mid := ha.comp hf
  have hl : IsPolyTime lastField := ha.comp ha
  have hdup : IsPolyTime fun z => frameCountEq [true]
      (tally false same (afterFrame z) (firstFrame z) []) :=
    polyFrameCountEq (polyConst [true]) (polyTally false polySame ha hf (polyConst []))
  have harc : IsPolyTime fun z => arcRaw (firstFrame z) (afterFrame z) :=
    combine Bool.and (combine Bool.and (polyNatLt hm hf) (polyNatLt (ha.comp hm) hf))
      (polyNotB (polyNatEq hm (ha.comp hm)))
  have hterm {g : Bits → Bits} (hg : IsPolyTime g) :
      IsPolyTime fun z => terminalRaw (n z) (g z) :=
    combine Bool.and (combine Bool.and (polyNatLt (hg.comp hf) hn) (polyNatLt (hg.comp hm) hn))
      (polyNatLt (polyConst []) (hg.comp hl))
  have h₁ := polyAllF (P := fun es a => frameCountEq [true] (tally false same a es [])) hdup he he
  have h₂ := polyAllF (P := fun _ a => one (lastField a))
    (polyNatEq (ha.comp hl) (polyConst [true])) (polyConst []) he
  have h₃ := combine Bool.and (combine Bool.and h₁ (polyAllF harc hn he)) h₂
  exact combine Bool.and (combine Bool.and (combine Bool.and h₃ (hterm hs)) (hterm ht))
    (polyNatEq (hs.comp hl) (polyConst [true]))

private theorem polyCheck {x w : Bits → Bits} (hx : IsPolyTime x) (hw : IsPolyTime w) :
    IsPolyTime fun z => checkRaw (x z) (w z) := by
  have hf := polyFirstFrame
  have ha := polyAfterFrame
  have he := (hx.comp ha).comp hf
  have hst := (hx.comp ha).comp ha
  have hs := hst.comp hf
  have ht := hst.comp ha
  have hj := polyAnyF (P := fun c a => anyF same a (firstFrame c) && anyF same a (afterFrame c))
    (combine Bool.and (polyAnyF polySame ha (hf.comp hf)) (polyAnyF polySame ha (hf.comp ha))) hw he
  have h := combine Bool.and (polyWF (hx.comp hf) he hs ht) (polyNotB hj)
  exact combine Bool.and (combine Bool.and h (polyPass he (hw.comp hf) hs))
    (polyPass he (hw.comp ha) ht)

private theorem polyVerify : IsPolyTime verify := by
  have h₃ := polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
    polyDecodable_nat)
  have hi : PolyDecodable Inst := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod (polyDecodable_list h₃) (polyDecodable_prod h₃ h₃))
  have hc : PolyDecodable Cert := polyDecodable_prod (polyDecodable_list h₃) (polyDecodable_list h₃)
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  refine polyFromRaw (combine Bool.and (combine Bool.and (hi _ hx) (hc _ hw))
    (polyCheck hx hw)) ?_
  rintro ⟨x, w⟩
  have h : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [verify, h, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode]

/-! ### A linear certificate bound -/

-- Keep the original frames, including any noncanonical encodings of the numbers.
private theorem filter_frames {E : Bits} {A : List Triple} (he : bitDecode E = some A)
    (p : Triple → Bool) : ∃ y : Bits, y.length ≤ E.length ∧ bitDecode y = some (A.filter p) := by
  change (undelimitBlocks E).bind (List.mapM bitDecode) = some A at he
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp he
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  have aux : ∃ ds : List Bits, (ds.map delimit).flatten.length ≤ (bs.map delimit).flatten.length ∧
      List.Forall₂ (fun b a => bitDecode b = some a) ds (A.filter p) := by
    clear he hm hb
    induction hf with
    | nil => exact ⟨[], le_rfl, .nil⟩
    | @cons b a bs as h _ ih =>
      obtain ⟨ds, hl, hd⟩ := ih
      cases ha : p a with
      | false =>
        refine ⟨ds, ?_, by simpa [ha] using hd⟩
        simp only [List.map_cons, List.flatten_cons, List.length_append]
        omega
      | true =>
        refine ⟨b :: ds, ?_, ?_⟩
        · simp only [List.map_cons, List.flatten_cons, List.length_append]
          omega
        · rw [List.filter_cons_of_pos ha]
          exact .cons h hd
  obtain ⟨ds, hl, hd⟩ := aux
  refine ⟨(ds.map delimit).flatten, by rwa [blocks_decode_sound hb], ?_⟩
  change (undelimitBlocks _).bind (List.mapM bitDecode) = _
  rw [undelimitBlocks_flatten_delimit]
  exact List.mapM_eq_some_iff_forall₂.mpr hd

private theorem certificate {x : Bits} {i : Inst} (hx : bitDecode x = some i)
    (hw : UnitWellFormed i) (h : DirectedTwoCommodityIntegralFlowFeasible i) :
    ∃ w : Bits, w.length ≤ 3 * x.length + 1 ∧ verify (x, w) = true := by
  obtain ⟨f, g, hcap, hf, hg⟩ := h
  obtain ⟨n, r, rfl, _, hr⟩ := decoded_pair_parts hx
  obtain ⟨E, t, rfl, he, _⟩ := decoded_pair_parts hr
  obtain ⟨u, hu, hfu⟩ := filter_frames he (used (i := i) f)
  obtain ⟨v, hv, hgv⟩ := filter_frames he (used (i := i) g)
  let c : Cert := (i.2.1.filter (used (i := i) f), i.2.1.filter (used (i := i) g))
  have hc : bitDecode (delimit u ++ v) = some c := by
    have h : (bitDecode (α := Cert) (delimit u ++ v)).isSome := by
      rw [decode_pair_isSome, undelimit_delimit, firstFrame_delimit, afterFrame_delimit, hfu, hgv]
      rfl
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨hu', hv'⟩ := decode_pair_fields hd
    rw [firstFrame_delimit, hfu] at hu'
    rw [afterFrame_delimit, hgv] at hv'
    exact hd.trans (congrArg some (Prod.ext (Option.some.inj hu').symm (Option.some.inj hv').symm))
  refine ⟨delimit u ++ v, ?_, (verify_iff hx hc).mpr ((check_iff hw c).mpr ?_)⟩
  · simp only [List.length_append, length_delimit]
    omega
  · have h₁ := recover hw f (fun u v => (Nat.le_add_right _ _).trans (hcap u v))
    have h₂ := recover hw g (fun u v => (Nat.le_add_left _ _).trans (hcap u v))
    dsimp only [c]
    rw [h₁, h₂]
    exact ⟨hcap, hf, hg⟩

/-- **DIRECTED TWO-COMMODITY INTEGRAL FLOW belongs to NP when every capacity is `1` and `R₁ =
1`.** A yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem directedTwoCommodityIntegralFlowUnitCapacity_mem_NP :
    unitCapacityDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 3 * Polynomial.X + 1, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := Inst) x with
  | none => simp [unitCapacityDec, hx, verify]
  | some i =>
    simp only [unitCapacityDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨w, hl, hv⟩ := certificate hx hw hf
      exact ⟨w, by simpa using hl, hv⟩
    · rintro ⟨w, _, hv⟩
      cases hc : bitDecode (α := Cert) w with
      | none => simp [verify, hc] at hv
      | some c =>
        have h := (verify_iff hx hc).mp hv
        exact ⟨h.1, _, _, (check_iff h.1 c).mp h⟩

end MetaMathlibExt.Complexity.NPComplete.DirectedTwoCommodityIntegralFlowUnitCapacity

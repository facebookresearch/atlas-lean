/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.TwoDedicatedProcessorPrecedenceSchedulingDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.TuringMachine.Composition

/-!
# NP membership for precedence scheduling on two dedicated processors

`twoDedicatedProcessorPrecedenceScheduling_mem_NP` uses a table of binary start times.
A checked enumeration of task indices allows pairwise comparisons on the table.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TwoDedicatedProcessorPrecedenceScheduling

open MetaMathlibExt.Complexity.NPComplete.PrecedenceConstrainedScheduling
  (PrecedenceConstrainedSchedulingInstance Task taskLength Prec running)

open MetaMathlibExt BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

section Helpers

private abbrev Bits := List Bool
private abbrev Cert := ℕ × List ℕ × List ℕ
private abbrev Edges := List (ℕ × ℕ)

private theorem natRead {x : Bits} {a : ℕ} (h : bitDecode x = some a) :
    decodeNat x = a := Option.some.inj h

private theorem blocks {x : Bits} {l : List ℕ} (h : bitDecode x = some l) :
    ∃ bs, undelimitBlocks x = some bs ∧ bs.map decodeNat = l := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some l at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  refine ⟨bs, hb, ?_⟩
  have key : ∀ {cs : List Bits} {k : List ℕ},
      List.Forall₂ (fun a b => bitDecode a = some b) cs k → cs.map decodeNat = k := by
    intro cs k hf
    induction hf with
    | nil => rfl
    | cons ha _ ih => simp [natRead ha, ih]
  exact key (List.mapM_eq_some_iff_forall₂.mp hm)

private theorem lookup {x : Bits} {l : List ℕ} (h : bitDecode x = some l) (j : Bits) :
    decodeNat (frameAt j x) = l.getD (decodeNat j) 0 := by
  obtain ⟨bs, hb, rfl⟩ := blocks h
  simp only [frameAt, hb, List.getD, List.getElem?_map]
  cases bs[decodeNat j]? <;> rfl

private theorem shifted {x : Bits} {l : List ℕ} (h : bitDecode x = some l) (n : Bits) :
    bitDecode (afterFrame (x ++ delimit n)) = some (l ++ [decodeNat n]).tail := by
  obtain ⟨bs, hb, rfl⟩ := blocks h
  rw [blocks_decode_sound hb]
  have aux (ys : List Bits) :
      bitDecode (ys.map delimit).flatten = some (ys.map decodeNat) := by
    change (undelimitBlocks _).bind (List.mapM bitDecode) = _
    rw [undelimitBlocks_flatten_delimit, Option.bind_some]
    apply List.mapM_eq_some_iff_forall₂.mpr
    induction ys with
    | nil => exact .nil
    | cons a ys ih => exact .cons rfl ih
  have e (ys : List Bits) :
      afterFrame (ys.map delimit).flatten = (ys.tail.map delimit).flatten := by
    cases ys <;> simp
  simpa [List.map_append, List.flatten_append] using
    (show bitDecode (afterFrame ((bs ++ [n]).map delimit).flatten) =
      some ((bs ++ [n]).map decodeNat).tail by rw [e, aux, List.map_tail])

private def rising (js : List ℕ) (n : ℕ) : Bool :=
  (js.zip (js ++ [n]).tail).all fun p => decide (p.1 < p.2)

private theorem rising_cons (a : ℕ) (js : List ℕ) (n : ℕ) :
    rising (a :: js) n = true ↔ a < (js ++ [n]).headD n ∧ rising js n = true := by
  cases js <;> simp [rising]

private theorem rise_bound {js : List ℕ} {n : ℕ} (h : rising js n) :
    (js ++ [n]).headD n + js.length ≤ n := by
  induction js with
  | nil => simp
  | cons a js ih =>
    obtain ⟨ha, ht⟩ := (rising_cons ..).mp h
    have := ih ht
    simp only [List.cons_append, List.headD_cons, List.length_cons]
    omega

private theorem rise_range (js : List ℕ) (k n : ℕ) (hl : k + js.length = n)
    (hb : k ≤ (js ++ [n]).headD n) :
    rising js n = true ↔ js = List.range' k js.length := by
  induction js generalizing k with
  | nil => simp [rising]
  | cons a js ih =>
    simp only [List.cons_append, List.headD_cons] at hb
    simp only [List.length_cons] at hl
    rw [rising_cons, List.length_cons, List.range'_succ, List.cons.injEq]
    constructor
    · rintro ⟨ha, ht⟩
      have := rise_bound ht
      exact ⟨by omega, (ih (k + 1) (by omega) (by omega)).mp ht⟩
    · rintro ⟨rfl, he⟩
      have he' : a + 1 ≤ (js ++ [n]).headD n := by
        cases js with
        | nil => simp; omega
        | cons b bs =>
          simp only [List.length_cons, List.range'_succ, List.cons.injEq] at he
          simp [he.1]
      exact ⟨he', (ih (a + 1) (by omega) he').mpr he⟩

private def enumOK (n j : Bits) : Bool :=
  frameCountEq n j && all2 (fun _ a b => decide (decodeNat a < decodeNat b))
    n j (afterFrame (j ++ delimit n))

private theorem enum_iff {j : Bits} {js : List ℕ} (hj : bitDecode j = some js) (n : Bits) :
    enumOK n j = true ↔ js = List.range (decodeNat n) := by
  unfold enumOK
  rw [frameCountEq_decode hj, all2_decode (Q := fun a b => decide (a < b)) hj
    (shifted hj n) (fun a b u v ha hb => by rw [natRead ha, natRead hb])]
  simp only [List.length_tail, List.length_append, List.length_singleton, Nat.add_sub_cancel,
    decide_true, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
  change js.length = decodeNat n ∧ rising js (decodeNat n) = true ↔ _
  rw [List.range_eq_range']
  constructor
  · rintro ⟨hl, hr⟩
    rw [← hl]
    exact (rise_range js 0 _ (by omega) (Nat.zero_le _)).mp (hl.symm ▸ hr)
  · intro he
    have hl : js.length = decodeNat n := by rw [he, List.length_range']
    exact ⟨hl, (rise_range js 0 _ (by omega) (Nat.zero_le _)).mpr (by rw [hl]; exact he)⟩

private theorem every {α : Type} [BitstringEncoding α] {x c : Bits} {l : List α}
    {p : Bits → Bits → Bool} (h : bitDecode x = some l) (q : α → Prop)
    (hp : ∀ b a, bitDecode b = some a → (p c b = true ↔ q a)) :
    allF p c x = true ↔ ∀ a ∈ l, q a := by
  classical
  rw [allF_decode (Q := fun a => decide (q a)) h (fun b a ha =>
    Bool.eq_iff_iff.mpr (by simp [hp b a ha]))]
  simp

private def sameEdge (p q : Bits) : Bool :=
  decide (decodeNat (firstFrame p) = decodeNat (firstFrame q)) &&
    decide (decodeNat (afterFrame p) = decodeNat (afterFrame q))

private def follows (c q : Bits) : Bool :=
  !decide (decodeNat (afterFrame (firstFrame c)) = decodeNat (firstFrame q)) ||
    anyF sameEdge (delimit (firstFrame (firstFrame c)) ++ afterFrame q) (afterFrame c)

private def closedEdges (e : Bits) : Bool :=
  allF (fun r p => allF follows (delimit p ++ r) r) e e

private def Closed (es : Edges) : Prop :=
  ∀ p ∈ es, ∀ q ∈ es, p.2 = q.1 → (p.1, q.2) ∈ es

private theorem closed_iff {e : Bits} {es : Edges} (he : bitDecode e = some es) :
    closedEdges e = true ↔ Closed es := by
  unfold closedEdges Closed
  apply every he
  intro b p hp
  apply every he
  intro d q hq
  obtain ⟨h₁, h₂⟩ := decode_pair_fields hp
  obtain ⟨h₃, h₄⟩ := decode_pair_fields hq
  simp only [follows, firstFrame_delimit, afterFrame_delimit, natRead h₂, natRead h₃]
  rw [anyF_decode (Q := fun z => decide ((p.1, q.2) = z)) he (by
    intro f z hz
    obtain ⟨h₅, h₆⟩ := decode_pair_fields hz
    simp [sameEdge, natRead h₁, natRead h₄, natRead h₅, natRead h₆, Prod.ext_iff])]
  simp [imp_iff_not_or]

private def edgeOK (c p : Bits) : Bool :=
  frameLt (firstFrame p) (firstFrame c) && frameLt (afterFrame p) (firstFrame c) &&
    decide (decodeNat (frameAt (firstFrame p) (afterFrame c)) <
      decodeNat (frameAt (afterFrame p) (afterFrame c)))

private def separate (c b : Bits) : Bool :=
  let a := firstFrame c
  let ps := firstFrame (afterFrame c)
  let ts := afterFrame (afterFrame c)
  decide (decodeNat a = decodeNat b) ||
    !decide (decodeNat (frameAt a ps) = decodeNat (frameAt b ps)) ||
    !decide (decodeNat (frameAt a ts) = decodeNat (frameAt b ts))

private def rows (c a : Bits) : Bool :=
  allF separate (delimit a ++ afterFrame c) (firstFrame c)

private def distinctSlots (j ps ts : Bits) : Bool :=
  allF rows (delimit j ++ (delimit ps ++ ts)) j

private def Separate (js ps ts : List ℕ) : Prop :=
  ∀ a ∈ js, ∀ b ∈ js, a ≠ b → ps.getD a 0 = ps.getD b 0 → ts.getD a 0 ≠ ts.getD b 0

private theorem slots_iff {j p t : Bits} {js ps ts : List ℕ} (hj : bitDecode j = some js)
    (hp : bitDecode p = some ps) (ht : bitDecode t = some ts) :
    distinctSlots j p t = true ↔ Separate js ps ts := by
  unfold distinctSlots Separate
  apply every hj
  intro x a ha
  simp only [rows, firstFrame_delimit, afterFrame_delimit]
  apply every hj
  intro y b hb
  simp [separate, lookup hp, lookup ht, natRead ha, natRead hb, or_assoc, imp_iff_not_or]

private def check (l m e d p n j t : Bits) : Bool :=
  decide (decodeNat m = decodeNat (bitEncode (2 : ℕ))) &&
    decide (decodeNat [] < decodeNat d) &&
    frameCountEq n l && frameCountEq n p && frameCountEq n t && enumOK n j &&
    allF (fun c b => decide (decodeNat b = decodeNat c)) (bitEncode (1 : ℕ)) l &&
    allF (fun c b => decide (decodeNat b < decodeNat c)) m p &&
    allF (fun c b => decide (decodeNat b < decodeNat c)) d t &&
    closedEdges e && allF edgeOK (delimit l ++ t) e && distinctSlots j p t

private def Valid (l : List ℕ) (m : ℕ) (es : Edges) (d : ℕ) (ps : List ℕ)
    (n : ℕ) (js ts : List ℕ) : Prop :=
  m = 2 ∧ 0 < d ∧ l.length = n ∧ ps.length = n ∧ ts.length = n ∧ js = List.range n ∧
  (∀ a ∈ l, a = 1) ∧ (∀ a ∈ ps, a < m) ∧ (∀ a ∈ ts, a < d) ∧ Closed es ∧
  (∀ z ∈ es, (z.1 < l.length ∧ z.2 < l.length) ∧ ts.getD z.1 0 < ts.getD z.2 0) ∧
  Separate js ps ts

private def raw (x w : Bits) : Bool :=
  let r := afterFrame (firstFrame x)
  check (firstFrame (firstFrame x)) (firstFrame r) (firstFrame (afterFrame r))
    (afterFrame (afterFrame r)) (afterFrame x) (firstFrame w)
    (firstFrame (afterFrame w)) (afterFrame (afterFrame w))

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := DedicatedProcessorsInstance) q.1).isSome &&
    (bitDecode (α := Cert) q.2).isSome && raw q.1 q.2

private theorem verify_iff {x w : Bits} {l ps js ts : List ℕ} {m d n : ℕ} {es : Edges}
    (hx : bitDecode x = some ((l, m, es, d), ps)) (hw : bitDecode w = some (n, js, ts)) :
    verify (x, w) = true ↔ Valid l m es d ps n js ts := by
  obtain ⟨hi, hp⟩ := decode_pair_fields hx
  obtain ⟨hl, hr⟩ := decode_pair_fields hi
  obtain ⟨hm, hs⟩ := decode_pair_fields hr
  obtain ⟨he, hd⟩ := decode_pair_fields hs
  obtain ⟨hn, hu⟩ := decode_pair_fields hw
  obtain ⟨hj, ht⟩ := decode_pair_fields hu
  have h₁ : decodeNat (bitEncode (1 : ℕ)) = 1 := natRead (bitDecode_bitEncode _)
  have h₂ : decodeNat (bitEncode (2 : ℕ)) = 2 := natRead (bitDecode_bitEncode _)
  have h₀ : decodeNat [] = 0 := rfl
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, raw, check, Bool.and_eq_true,
    frameCountEq_decode hl, frameCountEq_decode hp, frameCountEq_decode ht, enum_iff hj,
    natRead hm, natRead hd, natRead hn, h₀, h₂, decide_eq_true_eq, closed_iff he,
    slots_iff hj hp ht, and_assoc, Valid]
  rw [every hl (fun a => a = 1) (fun b a ha => by simp only [natRead ha, h₁, decide_eq_true_eq]),
    every hp (fun a => a < m) (fun b a ha => by
      simp only [natRead ha, natRead hm, decide_eq_true_eq]),
    every ht (fun a => a < d) (fun b a ha => by
      simp only [natRead ha, natRead hd, decide_eq_true_eq])]
  have hedge : allF edgeOK (delimit (firstFrame (firstFrame x)) ++ afterFrame (afterFrame w))
      (firstFrame (afterFrame (afterFrame (firstFrame x)))) = true ↔
      ∀ z ∈ es, (z.1 < l.length ∧ z.2 < l.length) ∧ ts.getD z.1 0 < ts.getD z.2 0 := by
    apply every he
    intro b z hz
    obtain ⟨ha, hb⟩ := decode_pair_fields hz
    simp [edgeOK, frameLt_decode hl, lookup ht, natRead ha, natRead hb]
  simp only [hedge, and_assoc]

private theorem polyRaw {X W : Bits → Bits} (hx : IsPolyTime X) (hw : IsPolyTime W) :
    IsPolyTime fun s => raw (X s) (W s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have hs : IsPolyTime fun s => sameEdge (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq (f.comp f) (a.comp f)) (polyNatEq (f.comp a) (a.comp a))
  have hf : IsPolyTime fun s => follows (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNotB (polyNatEq ((f.comp f).comp a) (a.comp f)))
      (polyAnyF hs (polyPack ((f.comp f).comp f) (a.comp a)) (f.comp a))
  have hc : IsPolyTime fun s => allF follows (delimit (afterFrame s) ++ firstFrame s)
      (firstFrame s) := polyAllF hf (polyPack a f) f
  have he : IsPolyTime fun s => edgeOK (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (polyFrameLt (a.comp f) (f.comp f))
      (polyFrameLt (a.comp a) (f.comp f)))
      (polyNatLt (polyFrameAt (a.comp f) (f.comp a)) (polyFrameAt (a.comp a) (f.comp a)))
  have p := (f.comp a).comp f
  have t := (f.comp a).comp a
  have hsep : IsPolyTime fun s => separate (firstFrame s) (afterFrame s) :=
    combine Bool.or (combine Bool.or (polyNatEq (f.comp f) a)
      (polyNotB (polyNatEq (polyFrameAt (f.comp f) p) (polyFrameAt a p))))
      (polyNotB (polyNatEq (polyFrameAt (f.comp f) t) (polyFrameAt a t)))
  have hrow : IsPolyTime fun s => rows (firstFrame s) (afterFrame s) :=
    polyAllF hsep (polyPack a (f.comp a)) (f.comp f)
  have hl := (hx.comp f).comp f
  have hr := (hx.comp f).comp a
  have hm := hr.comp f
  have hes := (hr.comp a).comp f
  have hd := (hr.comp a).comp a
  have hp := hx.comp a
  have hn := hw.comp f
  have hj := (hw.comp a).comp f
  have ht := (hw.comp a).comp a
  have henum : IsPolyTime fun s => enumOK (firstFrame (W s)) (firstFrame (afterFrame (W s))) :=
    combine Bool.and (polyFrameCountEq hn hj)
      (polyAll2 (P := fun _ x y => decide (decodeNat x < decodeNat y))
        (polyNatLt (a.comp f) (a.comp a)) hn hj ((polyAppend hj (hn.comp polyDelimit)).comp a))
  have h₁ := combine Bool.and (polyNatEq hm (polyConst (bitEncode (2 : ℕ))))
    (polyNatLt (polyConst []) hd)
  have h₂ := combine Bool.and (combine Bool.and (combine Bool.and h₁
    (polyFrameCountEq hn hl)) (polyFrameCountEq hn hp)) (polyFrameCountEq hn ht)
  have h₃ := combine Bool.and (combine Bool.and h₂ henum)
    (polyAllF (P := fun c b => decide (decodeNat b = decodeNat c))
      (polyNatEq a f) (polyConst (bitEncode (1 : ℕ))) hl)
  have h₄ := combine Bool.and (combine Bool.and h₃
    (polyAllF (P := fun c b => decide (decodeNat b < decodeNat c)) (polyNatLt a f) hm hp))
    (polyAllF (P := fun c b => decide (decodeNat b < decodeNat c)) (polyNatLt a f) hd ht)
  have h₅ := polyAllF (P := fun r b => allF follows (delimit b ++ r) r) hc hes hes
  exact combine Bool.and (combine Bool.and (combine Bool.and h₄ h₅)
    (polyAllF he (polyPack hl ht) hes)) (polyAllF hrow (polyPack hj (polyPack hp ht)) hj)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hn := polyDecodable_nat
  have hl := polyDecodable_list hn
  have hi : PolyDecodable DedicatedProcessorsInstance :=
    polyDecodable_prod (polyDecodable_prod hl (polyDecodable_prod hn
      (polyDecodable_prod (polyDecodable_list (polyDecodable_prod hn hn)) hn))) hl
  have hc : PolyDecodable Cert := polyDecodable_prod hn (polyDecodable_prod hl hl)
  have h := combine Bool.and (combine Bool.and (hi _ hx) (hc _ hw)) (polyRaw hx hw)
  refine polyFromRaw h fun ⟨x, w⟩ => ?_
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

private theorem unitLength {i : PrecedenceConstrainedSchedulingInstance}
    (h : ∀ a ∈ i.1, a = 1) (u : Task i) : taskLength i u = 1 :=
  h _ (List.get_mem _ _)

private theorem capacity (i : DedicatedProcessorsInstance) (hw : WellFormed i)
    (σ : Task i.1 → ℕ) (hs : ∀ a b, a ≠ b → processor i a = processor i b → σ a ≠ σ b)
    (u : ℕ) : (running i.1 σ u).card ≤ i.1.2.1 := by
  have time (a : Task i.1) (ha : a ∈ running i.1 σ u) : σ a = u := by
    obtain ⟨h₁, h₂⟩ := (Finset.mem_filter.mp ha).2
    rw [unitLength hw.1.1.1] at h₂
    omega
  rw [← Finset.card_range i.1.2.1]
  apply Finset.card_le_card_of_injOn (processor i)
  · intro a _
    apply Finset.mem_range.mpr
    have ha : a.val < i.2.length := by rw [hw.1.2.1]; exact a.isLt
    unfold processor
    rw [List.getD_eq_getElem _ _ ha]
    exact hw.1.2.2 _ (List.getElem_mem _)
  · intro a ha b hb he
    exact Classical.byContradiction fun h => hs a b h he ((time a ha).trans (time b hb).symm)

private theorem sound {l ps js ts : List ℕ} {m d n : ℕ} {es : Edges}
    (h : Valid l m es d ps n js ts) :
    WellFormed ((l, m, es, d), ps) ∧ DedicatedProcessorsFeasible ((l, m, es, d), ps) := by
  obtain ⟨hm, hd, rfl, hp, hlen, rfl, hl, hps, ht, hc, he, hs⟩ := h
  let i : DedicatedProcessorsInstance := ((l, m, es, d), ps)
  let σ : Task i.1 → ℕ := fun a => ts.getD a.val 0
  have order (a b : Task i.1) (hab : Prec i.1 a b) : σ a < σ b :=
    (he (a.val, b.val) hab).2
  have hw : WellFormed i := by
    refine ⟨⟨⟨hl, show 0 < m by omega, fun z hz => (he z hz).1, ?_, hd⟩, hp, hps⟩, hm⟩
    exact { irrefl := fun a ha => (lt_irrefl _) (order a a ha)
            trans := fun a b c hab hbc => hc (a.val, b.val) hab (b.val, c.val) hbc rfl }
  have sep (a b : Task i.1) (hne : a ≠ b) (hab : processor i a = processor i b) :
      σ a ≠ σ b :=
    hs a.val (List.mem_range.mpr a.isLt) b.val (List.mem_range.mpr b.isLt)
      (fun h => hne (Fin.ext h)) hab
  refine ⟨hw, σ, capacity i hw σ sep, ?_, ?_, ?_⟩
  · intro a
    rw [unitLength hw.1.1.1]
    change ts.getD a.val 0 < d
    have ha : a.val < ts.length := by
      have := a.isLt
      change a.val < l.length at this
      omega
    rw [List.getD_eq_getElem _ _ ha]
    exact ht _ (List.getElem_mem _)
  · intro a b hab
    rw [unitLength hw.1.1.1]
    exact order a b hab
  · intro a b hne hab
    rw [unitLength hw.1.1.1, unitLength hw.1.1.1]
    exact lt_or_gt_of_ne (sep a b hne hab)

private theorem complete {l ps : List ℕ} {m d : ℕ} {es : Edges}
    (hw : WellFormed ((l, m, es, d), ps))
    (hf : DedicatedProcessorsFeasible ((l, m, es, d), ps)) :
    ∃ ts : List ℕ, Valid l m es d ps l.length (List.range l.length) ts := by
  obtain ⟨⟨⟨hl, _, he, ho, hd⟩, hp, hps⟩, hm⟩ := hw
  obtain ⟨σ, _, ht, hr, hs⟩ := hf
  let i : PrecedenceConstrainedSchedulingInstance := (l, m, es, d)
  let ts := List.ofFn σ
  have read (a : Task i) : ts.getD a.val 0 = σ a := by
    have ha : a.val < ts.length := by
      change a.val < (List.ofFn σ).length
      rw [List.length_ofFn]
      exact a.isLt
    rw [List.getD_eq_getElem _ _ ha]
    simp [ts]
  refine ⟨ts, hm, hd, rfl, hp, List.length_ofFn, rfl, hl, hps, ?_, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hv
    have := ht a
    rw [unitLength hl] at this
    exact this
  · intro p h₁ q h₂ heq
    obtain ⟨a, b⟩ := p
    obtain ⟨c, e⟩ := q
    change b = c at heq
    subst c
    exact ho.trans ⟨a, (he _ h₁).1⟩ ⟨b, (he _ h₁).2⟩ ⟨e, (he _ h₂).2⟩ h₁ h₂
  · intro z hz
    have h := he z hz
    refine ⟨h, ?_⟩
    let a : Task i := ⟨z.1, h.1⟩
    let b : Task i := ⟨z.2, h.2⟩
    have hab := hr a b hz
    rw [unitLength hl] at hab
    change ts.getD a.val 0 < ts.getD b.val 0
    rw [read a, read b]
    exact hab
  · intro a ha b hb hne heq
    let u : Task i := ⟨a, List.mem_range.mp ha⟩
    let v : Task i := ⟨b, List.mem_range.mp hb⟩
    have h := hs u v (fun e => hne (congrArg Fin.val e)) heq
    rw [unitLength hl, unitLength hl] at h
    change ts.getD u.val 0 ≠ ts.getD v.val 0
    rw [read u, read v]
    omega

private theorem inputBounds {x : Bits} {l ps : List ℕ} {m d : ℕ} {es : Edges}
    (hx : bitDecode x = some ((l, m, es, d), ps)) :
    l.length ≤ x.length ∧ d.size ≤ x.length + 1 := by
  obtain ⟨i, p, rfl, hi, _⟩ := decoded_pair_parts hx
  have hl := decoded_fst_list_length_le hi
  obtain ⟨u, r, rfl, _, hr⟩ := decoded_pair_parts hi
  obtain ⟨v, s, rfl, _, hs⟩ := decoded_pair_parts hr
  obtain ⟨e, b, rfl, _, hb⟩ := decoded_pair_parts hs
  have hd := Cslib.Complexity.FramedCNF.length_normalizeNat_le b
  rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, natRead hb,
    BinaryNatEncoding.length_encodeNat] at hd
  simp only [List.length_append, length_delimit] at hl ⊢
  omega

open Polynomial in
private noncomputable def bound : Polynomial ℕ :=
  2 * (X + 1) + 1 + (2 * (X * (2 * X + 1)) + 1 + X * (2 * (X + 1) + 1))

private theorem short {x : Bits} {l ps ts : List ℕ} {m d : ℕ} {es : Edges}
    (hx : bitDecode x = some ((l, m, es, d), ps))
    (h : Valid l m es d ps l.length (List.range l.length) ts) :
    (bitEncode (l.length, List.range l.length, ts)).length ≤ bound.eval x.length := by
  obtain ⟨hl, hd⟩ := inputBounds hx
  obtain ⟨_, _, _, _, ht, _, _, _, htime, _⟩ := h
  have hj := bounded_nat_list_encode_length_le (List.range l.length) x.length
    (by simpa using hl) (fun a ha => (List.mem_range.mp ha).trans_le hl)
  have hb := (list_nat_encode_length_le ts (x.length + 1)
    (fun a ha => (Nat.size_le_size (htime a ha).le).trans hd)).trans
      (Nat.mul_le_mul_right _ (ht.trans_le hl))
  have hn : l.length.size ≤ x.length + 1 := by
    apply Nat.size_le.mpr
    apply hl.trans_lt
    clear hl hd hx hj hb
    generalize x.length = k
    induction k with
    | zero => decide
    | succ k ih => rw [pow_succ]; omega
  change (delimit (bitEncode l.length) ++ (delimit (bitEncode (List.range l.length)) ++
    bitEncode ts)).length ≤ _
  simp [bound, length_delimit]
  omega

end Helpers

/-- **PRECEDENCE CONSTRAINED SCHEDULING belongs to NP on 2 dedicated processors.** A yes-instance
has a polynomially bounded certificate checkable in polynomial time. -/
public theorem twoDedicatedProcessorPrecedenceScheduling_mem_NP :
    twoDedicatedProcessorPrecedenceSchedulingDec ∈ Cslib.Complexity.NP
    := by
  classical
  refine ⟨bound, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := DedicatedProcessorsInstance) x with
  | none => simp [twoDedicatedProcessorPrecedenceSchedulingDec, hx, verify]
  | some i =>
    obtain ⟨⟨l, m, es, d⟩, ps⟩ := i
    simp only [twoDedicatedProcessorPrecedenceSchedulingDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨ts, h⟩ := complete hw hf
      exact ⟨_, short hx h, (verify_iff hx (bitDecode_bitEncode _)).mpr h⟩
    · rintro ⟨w, _, hv⟩
      cases hw : bitDecode (α := Cert) w with
      | none => simp [verify, hw] at hv
      | some c =>
        obtain ⟨n, js, ts⟩ := c
        exact sound ((verify_iff hx hw).mp hv)

end MetaMathlibExt.Complexity.NPComplete.TwoDedicatedProcessorPrecedenceScheduling

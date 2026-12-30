/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.DirectedTwoCommodityIntegralFlowDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# DIRECTED TWO-COMMODITY INTEGRAL FLOW belongs to NP

The certificate lists one pair of flows per arc, repeating its endpoints. The verifier
checks the records in lockstep, then sums the incoming and outgoing amounts at each
endpoint and at each sink. It never enumerates the vertices: their count is binary.

The checks work on arbitrary decodable payloads. To sum a selected field of records,
a frame loop collects the contributions and the PARTITION reduction computes their sum
as the target of a SUBSET SUM instance.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.DirectedTwoCommodityIntegralFlow

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
  (Bits polyConst polyDecode polyEncode polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### Polynomial checks on decodable data -/

section

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

/-- There is a polynomial-time bit-string map that, whenever its input decodes to `a`,
returns a string decoding to `f a`. The output is unrestricted on undecodable inputs. -/
def Reads (f : α → β) : Prop :=
  ∃ r : Bits → Bits, IsPolyTime r ∧ ∀ {x a}, bitDecode x = some a → bitDecode (r x) = some (f a)

/-- A polynomial-time Boolean test agrees with the predicate on every successfully
decoded input, including noncanonical encodings. -/
def Checks (p : α → Prop) : Prop :=
  ∃ r : Bits → Bool, IsPolyTime r ∧ ∀ {x a}, bitDecode x = some a → (r x = true ↔ p a)

/-- Framing a decodable first field and appending a decodable second field gives
a decoding of their ordered pair. -/
theorem unpack {x y : Bits} {a : α} {b : β} (ha : bitDecode x = some a)
    (hb : bitDecode y = some b) : bitDecode (delimit x ++ y) = some (a, b) := by
  change (match undelimit (delimit x ++ y) with
    | none => none
    | some (u, v) => match bitDecode (α := α) u, bitDecode (α := β) v with
      | some c, some d => some (c, d)
      | _, _ => none) = _
  simp [ha, hb]

/-- The identity can be read in polynomial time on all decodable inputs. -/
theorem readSelf : Reads (fun a : α => a) :=
  ⟨fun s => s, polyDecode polyEncode, fun h => h⟩

/-- The first field of a polynomial-time readable pair is polynomial-time readable. -/
theorem Reads.fst {f : α → β × γ} (h : Reads f) : Reads fun a => (f a).1 := by
  obtain ⟨r, hr, er⟩ := h
  exact ⟨_, hr.comp polyFirstFrame, fun hx => (decode_pair_fields (er hx)).1⟩

/-- The second field of a polynomial-time readable pair is polynomial-time readable. -/
theorem Reads.snd {f : α → β × γ} (h : Reads f) : Reads fun a => (f a).2 := by
  obtain ⟨r, hr, er⟩ := h
  exact ⟨_, hr.comp polyAfterFrame, fun hx => (decode_pair_fields (er hx)).2⟩

private theorem Reads.inContext {f : α → β} (hf : Reads f) (γ : Type) [BitstringEncoding γ] :
    Reads fun z : α × γ => f z.1 := by
  obtain ⟨_, h, e⟩ := hf
  exact ⟨_, polyFirstFrame.comp h, fun hx => e (decode_pair_fields hx).1⟩

/-- A fixed natural number is polynomial-time readable on any encoded input type. -/
theorem readConst (n : ℕ) : Reads fun _ : α => n :=
  ⟨_, polyConst (bitEncode n), fun _ => bitDecode_bitEncode n⟩

/-- The conjunction of two polynomial-time checks is polynomial-time checkable. -/
theorem Checks.and {p q : α → Prop} (hp : Checks p) (hq : Checks q) :
    Checks fun a => p a ∧ q a := by
  obtain ⟨_, h, e⟩ := hp
  obtain ⟨_, k, d⟩ := hq
  exact ⟨_, combine Bool.and h k, fun hx => by rw [Bool.and_eq_true, e hx, d hx]⟩

/-- The negation of a polynomial-time check is polynomial-time checkable. -/
theorem Checks.not {p : α → Prop} (hp : Checks p) : Checks fun a => ¬p a := by
  obtain ⟨_, h, e⟩ := hp
  exact ⟨_, polyNotB h, fun hx => by simp [← e hx]⟩

/-- An implication between two polynomial-time checks is polynomial-time checkable. -/
theorem Checks.imp {p q : α → Prop} (hp : Checks p) (hq : Checks q) :
    Checks fun a => p a → q a := by
  obtain ⟨_, h, e⟩ := hp.not
  obtain ⟨_, k, d⟩ := hq
  exact ⟨_, combine Bool.or h k, fun hx => by rw [Bool.or_eq_true, e hx, d hx, or_iff_not_imp_left,
    not_not]⟩

/-- Equality of polynomial-time readable naturals is polynomial-time checkable. -/
theorem Reads.eq {f g : α → ℕ} (hf : Reads f) (hg : Reads g) :
    Checks fun a => f a = g a := by
  obtain ⟨_, h, e⟩ := hf
  obtain ⟨_, k, d⟩ := hg
  exact ⟨_, polyNatEq h k, fun hx => by
    rw [decide_eq_true_eq, Option.some.inj (e hx), Option.some.inj (d hx)]⟩

/-- Strict order of polynomial-time readable naturals is polynomial-time checkable. -/
theorem Reads.lt {f g : α → ℕ} (hf : Reads f) (hg : Reads g) :
    Checks fun a => f a < g a := by
  obtain ⟨_, h, e⟩ := hf
  obtain ⟨_, k, d⟩ := hg
  exact ⟨_, polyNatLt h k, fun hx => by
    rw [decide_eq_true_eq, Option.some.inj (e hx), Option.some.inj (d hx)]⟩

/-- Weak order of polynomial-time readable naturals is polynomial-time checkable. -/
theorem Reads.le {f g : α → ℕ} (hf : Reads f) (hg : Reads g) :
    Checks fun a => f a ≤ g a := by
  simpa only [not_lt] using (hg.lt hf).not

/-- A polynomial-time check on an input and a list entry can be checked for every
entry of a polynomial-time readable list in polynomial time. -/
theorem Reads.all {f : α → List β} {p : α → β → Prop} (hf : Reads f)
    (hp : Checks fun z : α × β => p z.1 z.2) : Checks fun a => ∀ b ∈ f a, p a b := by
  classical
  obtain ⟨_, h, e⟩ := hf
  obtain ⟨r, hr, er⟩ := hp
  have hi : IsPolyTime (fun s : Bits => s) := polyDecode polyEncode
  refine ⟨_, polyAllF (P := fun c x => r (delimit c ++ x))
    ((polyPack polyFirstFrame polyAfterFrame).comp hr) hi h, ?_⟩
  intro x a hx
  rw [allF_decode (Q := fun b => decide (p a b)) (e hx) (fun y b hy =>
    Bool.eq_iff_iff.2 (by rw [decide_eq_true_eq]; exact er (unpack hx hy)))]
  simp

/-- Two polynomial-time readable lists can be checked in polynomial time for equal
length and a polynomial-time relation on corresponding entries. -/
theorem Reads.both {f : α → List β} {g : α → List γ} {p : β → γ → Prop}
    (hf : Reads f) (hg : Reads g) (hp : Checks fun z : β × γ => p z.1 z.2) :
    Checks fun a => List.Forall₂ p (f a) (g a) := by
  classical
  obtain ⟨_, h, e⟩ := hf
  obtain ⟨_, k, d⟩ := hg
  obtain ⟨r, hr, er⟩ := hp
  refine ⟨_, polyAll2 (P := fun _ x y => r (delimit x ++ y))
    ((polyPack (polyAfterFrame.comp polyFirstFrame) (polyAfterFrame.comp polyAfterFrame)).comp hr)
    (polyConst []) h k, ?_⟩
  intro x a hx
  rw [all2_decode (Q := fun b c => decide (p b c)) (e hx) (d hx) (fun u v b c hu hv =>
    Bool.eq_iff_iff.2 (by rw [decide_eq_true_eq]; exact er (unpack hu hv)))]
  simp [List.forall₂_iff_zip, Prod.forall]

private def sumBits (s : Bits) : Bits := firstFrame (Partition.reduceToSubsetSum s)

private theorem polySumBits : IsPolyTime sumBits :=
  Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp polyFirstFrame

private theorem sumBits_spec {s : Bits} {l : List ℕ} (h : bitDecode s = some l) :
    bitDecode (sumBits s) = some l.sum := by
  simp only [sumBits, Partition.reduceToSubsetSum, h, Cslib.Complexity.Karp.encodeSS,
    firstFrame_delimit]
  exact bitDecode_bitEncode l.sum

/-- The sum of a polynomial-time readable list of naturals is readable in polynomial time. -/
theorem Reads.sum {f : α → List ℕ} (hf : Reads f) : Reads fun a => (f a).sum := by
  obtain ⟨_, h, e⟩ := hf
  exact ⟨_, h.comp polySumBits, fun hx => sumBits_spec (e hx)⟩

/-- The sum of two polynomial-time readable naturals is readable in polynomial time. -/
theorem Reads.add {f g : α → ℕ} (hf : Reads f) (hg : Reads g) :
    Reads fun a => f a + g a := by
  obtain ⟨_, h, e⟩ := hf
  obtain ⟨_, k, d⟩ := hg
  refine ⟨_, (polyPack h (polyPack k (polyConst []))).comp polySumBits, ?_⟩
  intro x a hx
  have he : bitDecode (α := List ℕ) [] = some [] := rfl
  simpa only [Function.comp_apply, List.sum_cons, List.sum_nil, add_zero] using
    sumBits_spec (l := [f a, g a]) (s := delimit _ ++ (delimit _ ++ [])) (by
      rw [decode_list_delimit, e hx, decode_list_delimit, d hx, he]; rfl)

/-! ### Summing a field over selected records -/

-- The context is fixed, the unread list shrinks, and the output receives a single
-- number per record. The order of the contributions does not matter.
private def collectStep (p : Bits → Bool) (w : Bits → Bits) (s : Bits) : Bits :=
  let c := firstFrame s
  let xs := firstFrame (afterFrame s)
  let b := firstFrame xs
  if xs.isEmpty then s else
    delimit c ++ (delimit (afterFrame xs) ++
      (delimit (if p (delimit c ++ b) then w b else []) ++ afterFrame (afterFrame s)))

private theorem polyCollect {p : Bits → Bool} {w : Bits → Bits} (hp : IsPolyTime p)
    (hw : IsPolyTime w) (hl : ∀ b, (w b).length ≤ b.length + 1) :
    IsPolyTime fun s => (collectStep p w)^[ (bitEncode s).length + 1 ] s := by
  have hx := polyAfterFrame.comp polyFirstFrame
  have hb := hx.comp polyFirstFrame
  have hi : IsPolyTime (fun s : Bits => s) := polyDecode polyEncode
  have hs : IsPolyTime (collectStep p w) :=
    polyIte (hx.comp polyIsEmpty) hi (polyPack polyFirstFrame (polyPack (hx.comp polyAfterFrame)
      (polyPack (polyIte ((polyPack polyFirstFrame hb).comp hp) (hb.comp hw) (polyConst []))
        (polyAfterFrame.comp polyAfterFrame))))
  apply IsPolyTime.iterate hs 15
  intro s
  rw [length_bitEncode_bits, length_bitEncode_bits]
  have := length_frames s
  have h₁ := length_frames (afterFrame s)
  have h₂ := length_frames (firstFrame (afterFrame s))
  have h₃ := hl (firstFrame (firstFrame (afterFrame s)))
  simp only [collectStep]
  split
  · omega
  · simp only [List.length_append, length_delimit]
    split
    · omega
    · rw [List.length_nil]; omega

/-- Sum the natural weights of the list entries satisfying a decidable predicate,
counting repetitions. -/
def total (xs : List β) (P : β → Prop) [DecidablePred P] (w : β → ℕ) : ℕ :=
  (xs.map fun b => if P b then w b else 0).sum

private theorem collect_spec {p : Bits → Bool} {w : Bits → Bits} {c : Bits}
    {P : β → Prop} [DecidablePred P] {W : β → ℕ}
    (hp : ∀ {b v}, bitDecode b = some v → (p (delimit c ++ b) = true ↔ P v))
    (hw : ∀ {b v}, bitDecode b = some v → bitDecode (w b) = some (W v))
    {bs : List Bits} {xs : List β} (h : List.Forall₂ (fun b a => bitDecode b = some a) bs xs)
    (k : ℕ) (hk : xs.length ≤ k) {r : Bits} {ns : List ℕ} (hr : bitDecode r = some ns) :
    bitDecode (sumBits (afterFrame (afterFrame ((collectStep p w)^[k]
      (delimit c ++ (delimit (bs.map delimit).flatten ++ r)))))) =
        some (total xs P W + ns.sum) := by
  induction h generalizing k r ns with
  | nil =>
    have he : collectStep p w (delimit c ++ (delimit [] ++ r)) =
        delimit c ++ (delimit [] ++ r) := by simp [collectStep]
    simp only [List.map_nil, List.flatten_nil, Function.iterate_fixed he, afterFrame_delimit,
      sumBits_spec hr, total, List.sum_nil, zero_add]
  | @cons b a bs xs ha _ ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      let u := if p (delimit c ++ b) then w b else []
      have hu : bitDecode u = some (if P a then W a else 0) := by
        simp only [u, hp ha]
        split
        · exact hw ha
        · rfl
      have hn : bitDecode (delimit u ++ r) = some ((if P a then W a else 0) :: ns) := by
        rw [decode_list_delimit, hu, hr]; rfl
      have hne : (delimit b ++ (bs.map delimit).flatten).isEmpty = false := by
        cases b <;> simp [delimit]
      rw [Function.iterate_succ_apply]
      simp only [List.map_cons, List.flatten_cons, collectStep, firstFrame_delimit,
        afterFrame_delimit, hne, Bool.false_eq_true, ↓reduceIte]
      rw [ih k (by simpa using hk) hn]
      simp only [total, List.map_cons, List.sum_cons, Option.some.injEq]
      omega

/-- The selected total of a polynomial-time readable list is polynomial-time readable
if selection is polynomial-time checkable on input-entry pairs and a polynomial-time map
reads each weight from its entry, increasing any payload length by at most one bit. -/
theorem Reads.totalOf {f : α → List β} {P : α → β → Prop} [∀ a, DecidablePred (P a)]
    {W : β → ℕ} (hf : Reads f) (hp : Checks fun z : α × β => P z.1 z.2)
    {w : Bits → Bits} (hw : IsPolyTime w) (hl : ∀ b, (w b).length ≤ b.length + 1)
    (ew : ∀ {b v}, bitDecode b = some v → bitDecode (w b) = some (W v)) :
    Reads fun a => total (f a) (P a) W := by
  obtain ⟨r, hr, er⟩ := hf
  obtain ⟨p, h, e⟩ := hp
  have hi : IsPolyTime (fun s : Bits => s) := polyDecode polyEncode
  have hinit := polyPack hi (polyPack hr (polyConst []))
  refine ⟨_, (((hinit.comp (polyCollect h hw hl)).comp polyAfterFrame).comp
    polyAfterFrame).comp polySumBits, ?_⟩
  intro x a hx
  have hd := er hx
  have hlen := decoded_list_length_le hd
  change (undelimitBlocks (r x)).bind (List.mapM bitDecode) = some (f a) at hd
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hd
  have he := blocks_decode_sound hb
  have hnil : bitDecode (α := List ℕ) [] = some [] := rfl
  have hk : (f a).length ≤ (bitEncode (delimit x ++ (delimit (r x) ++ []))).length + 1 := by
    simp only [length_bitEncode_bits, List.length_append, length_delimit]; omega
  have hs := collect_spec (c := x) (p := p) (P := P a) (fun ha => e (unpack hx ha)) ew
    (List.mapM_eq_some_iff_forall₂.mp hm) _ hk hnil
  rw [← he, List.sum_nil, add_zero] at hs
  exact hs

end

/-! ### The sparse certificate and the checks it must pass -/

private abbrev Inst := DirectedTwoCommodityIntegralFlowInstance
private abbrev Record := ℕ × ℕ × ℕ
private abbrev Entry := (ℕ × ℕ) × (ℕ × ℕ)
private abbrev Cert := List Entry

private def key (a : Record) := (a.1, a.2.1)

private def link (a : Record) (e : Entry) : Prop :=
  key a = e.1 ∧ e.2.1 + e.2.2 ≤ a.2.2

private def incoming (C : Cert) (w : Entry → ℕ) (v : ℕ) := total C (fun e => e.1.2 = v) w
private def outgoing (C : Cert) (w : Entry → ℕ) (v : ℕ) := total C (fun e => e.1.1 = v) w

private def balanced (C : Cert) (w : Entry → ℕ) (t : Record) (v : ℕ) : Prop :=
  v ≠ t.1 → v ≠ t.2.1 → incoming C w v = outgoing C w v

private def passes (C : Cert) (w : Entry → ℕ) (t : Record) : Prop :=
  (∀ e ∈ C, balanced C w t e.1.1 ∧ balanced C w t e.1.2) ∧
    t.2.2 + outgoing C w t.2.1 ≤ incoming C w t.2.1

private def check (i : Inst) (C : Cert) : Prop :=
  WellFormed i ∧ List.Forall₂ link i.2.1 C ∧
    passes C (fun e => e.2.1) i.2.2.1 ∧ passes C (fun e => e.2.2) i.2.2.2

private theorem countKey (k : ℕ × ℕ) (l : List Record) :
    total l (fun a => key a = k) (fun _ => 1) = (l.map key).count k := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [total, List.map_cons, List.sum_cons, List.count_cons, beq_iff_eq] at ih ⊢
    rw [ih, add_comm]

section

variable {α : Type} [BitstringEncoding α]

private theorem Reads.pairEq {f g : α → ℕ × ℕ} (hf : Reads f) (hg : Reads g) :
    Checks fun a => f a = g a := by
  simpa only [Prod.ext_iff] using (hf.fst.eq hg.fst).and (hf.snd.eq hg.snd)

private theorem Reads.keyOf {f : α → Record} (hf : Reads f) : Reads fun a => key (f a) := by
  obtain ⟨_, h, e⟩ := hf.fst
  obtain ⟨_, k, d⟩ := hf.snd.fst
  exact ⟨_, polyPack h k, fun hx => unpack (e hx) (d hx)⟩

private theorem checkWF {f : α → Inst} (hi : Reads f) : Checks fun a => WellFormed (f a) := by
  have hr := hi.snd.fst
  have hrow := readSelf (α := α × Record)
  have hpair := readSelf (α := (α × Record) × Record)
  have hcount : Reads fun z : α × Record => ((f z.1).2.1.map key).count (key z.2) := by
    simp only [← countKey]
    exact (hr.inContext Record).totalOf (P := fun z b => key b = key z.2)
      (hpair.snd.keyOf.pairEq hpair.fst.snd.keyOf) (polyConst (bitEncode (1 : ℕ)))
      (fun b => by change 1 ≤ b.length + 1; omega) (fun _ => bitDecode_bitEncode 1)
  have hn := hi.fst.inContext Record
  have terminal {g : α → Record} (hg : Reads g) :=
    (hg.fst.lt hi.fst).and ((hg.snd.fst.lt hi.fst).and ((readConst 0).lt hg.snd.snd))
  have nd := hr.all (p := fun a b => ((f a).2.1.map key).count (key b) = 1)
    (hcount.eq (readConst 1))
  have ends := hr.all (p := fun a b => b.1 < (f a).1 ∧ b.2.1 < (f a).1 ∧ b.1 ≠ b.2.1)
    ((hrow.snd.fst.lt hn).and ((hrow.snd.snd.fst.lt hn).and
      (hrow.snd.fst.eq hrow.snd.snd.fst).not))
  have caps := hr.all (p := fun _ b => 0 < b.2.2) ((readConst 0).lt hrow.snd.snd.snd)
  simpa only [WellFormed, arcs, key, List.nodup_iff_count_eq_one, List.mem_map,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] using!
    (nd.and ends).and (caps.and ((terminal hi.snd.snd.fst).and (terminal hi.snd.snd.snd)))

-- A flow field of an entry can be read without increasing its length.
private def Field (W : Entry → ℕ) : Prop :=
  ∃ w : Bits → Bits, IsPolyTime w ∧ (∀ b, (w b).length ≤ b.length + 1) ∧
    ∀ {b v}, bitDecode b = some v → bitDecode (w b) = some (W v)

private theorem checkPasses {C : α → Cert} {t : α → Record} {W : Entry → ℕ}
    (hc : Reads C) (ht : Reads t) (hw : Field W) : Checks fun a => passes (C a) W (t a) := by
  obtain ⟨w, h, l, e⟩ := hw
  have sums {β : Type} [BitstringEncoding β] {D : β → Cert} {v : β → ℕ}
      (hd : Reads D) (hv : Reads v) :
      Reads (fun b => incoming (D b) W (v b)) ∧ Reads (fun b => outgoing (D b) W (v b)) := by
    have hrow := readSelf (α := β × Entry)
    have hv' := hv.inContext Entry
    exact ⟨hd.totalOf (P := fun b (a : Entry) => a.1.2 = v b) (hrow.snd.fst.snd.eq hv') h l e,
      hd.totalOf (P := fun b (a : Entry) => a.1.1 = v b) (hrow.snd.fst.fst.eq hv') h l e⟩
  have sink := sums hc ht.snd.fst
  refine Checks.and (hc.all (p := fun a b => balanced (C a) W (t a) b.1.1 ∧
    balanced (C a) W (t a) b.1.2) ?_) ((ht.snd.snd.add sink.2).le sink.1)
  have hc' := hc.inContext Entry
  have ht' := ht.inContext Entry
  have bal {v : α × Entry → ℕ} (hv : Reads v) :
      Checks fun z => balanced (C z.1) W (t z.1) (v z) :=
    (hv.eq ht'.fst).not.imp ((hv.eq ht'.snd.fst).not.imp
      ((sums hc' hv).1.eq (sums hc' hv).2))
  have hr := (readSelf (α := α × Entry)).snd.fst
  exact (bal hr.fst).and (bal hr.snd)

end

private theorem checkPoly : Checks fun z : Inst × Cert => check z.1 z.2 := by
  have hr := readSelf (α := Inst × Cert)
  have he := readSelf (α := Record × Entry)
  have hlink : Checks fun z : Record × Entry => link z.1 z.2 :=
    (he.fst.keyOf.pairEq he.snd.fst).and
      ((he.snd.snd.fst.add he.snd.snd.snd).le he.fst.snd.snd)
  have h₁ : Field fun e => e.2.1 :=
    ⟨_, polyAfterFrame.comp polyFirstFrame, fun b => by
      have := length_frames (afterFrame b); have := length_afterFrame_le b
      simp only [Function.comp_apply]; omega,
      fun hx => (decode_pair_fields (decode_pair_fields hx).2).1⟩
  have h₂ : Field fun e => e.2.2 :=
    ⟨_, polyAfterFrame.comp polyAfterFrame, fun b => by
      have h := length_afterFrame_le (afterFrame b); have := length_afterFrame_le b
      simp only [Function.comp_apply]; omega,
      fun hx => (decode_pair_fields (decode_pair_fields hx).2).2⟩
  exact (checkWF hr.fst).and ((hr.fst.snd.fst.both (p := link) hr.snd hlink).and
    ((checkPasses hr.snd hr.fst.snd.snd.fst h₁).and (checkPasses hr.snd hr.fst.snd.snd.snd h₂)))

/-! ### Relating the sparse totals to flows on all pairs -/

private def amount {n : ℕ} (C : Cert) (w : Entry → ℕ) (u v : Fin n) :=
  total C (fun e => e.1 = (u.val, v.val)) w

private theorem amount_mem {n : ℕ} {C : Cert} (hd : (C.map Prod.fst).Nodup)
    (w : Entry → ℕ) {u v : Fin n} {e : Entry} (he : e ∈ C) (hk : e.1 = (u.val, v.val)) :
    amount C w u v = w e := by
  have aux (D : Cert) : (D.map fun d => if d.1 = e.1 then w e else 0).sum =
      (D.map Prod.fst).count e.1 * w e := by
    induction D with
    | nil => simp
    | cons d D ih =>
      simp only [List.map_cons, List.sum_cons, List.count_cons, ih, beq_iff_eq, add_mul]
      split <;> simp [add_comm]
  unfold amount total
  rw [← hk, List.map_congr_left (g := fun d => if d.1 = e.1 then w e else 0) (by
    intro d h
    split
    · rename_i eq
      rw [List.inj_on_of_nodup_map hd h he eq]
    · rfl), aux, List.count_eq_one_of_mem hd (List.mem_map_of_mem he), one_mul]

private theorem amount_absent {n : ℕ} {C : Cert} (w : Entry → ℕ) {u v : Fin n}
    (ha : (u.val, v.val) ∉ C.map Prod.fst) : amount C w u v = 0 := by
  unfold amount total
  refine List.sum_eq_zero_iff.mpr ?_
  intro x hx
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
  exact ite_eq_right fun h => ha (List.mem_map.mpr ⟨e, he, h⟩)

private theorem capacity_mem {i : Inst} (hi : WellFormed i) {a : Record} (ha : a ∈ i.2.1) :
    capacity i a.1 a.2.1 = a.2.2 := by
  unfold capacity
  cases h : i.2.1.find? (fun b => decide (b.1 = a.1 ∧ b.2.1 = a.2.1)) with
  | none => exact False.elim ((List.find?_eq_none.mp h a ha) (by simp))
  | some b =>
    have hb := List.mem_of_find?_eq_some h
    have hk := List.find?_some h
    simp only [decide_eq_true_eq] at hk
    have eq : b = a := List.inj_on_of_nodup_map hi.1.1 hb ha (Prod.ext hk.1 hk.2)
    subst b
    rfl

private theorem capacity_absent {i : Inst} {u v : ℕ} (ha : (u, v) ∉ arcs i) :
    capacity i u v = 0 := by
  have hn : i.2.1.find? (fun b => decide (b.1 = u ∧ b.2.1 = v)) = none := by
    refine List.find?_eq_none.mpr fun a h hm => ha (List.mem_map.mpr ⟨a, h, ?_⟩)
    exact Prod.ext (of_decide_eq_true hm).1 (of_decide_eq_true hm).2
  rw [capacity, hn]
  rfl

private theorem linked {l : List Record} {C : Cert} (h : List.Forall₂ link l C) :
    C.map Prod.fst = l.map key ∧ ∀ e ∈ C, ∃ a ∈ l, link a e := by
  induction h with
  | nil => simp
  | @cons a e l C h _ ih =>
    refine ⟨by simp [ih.1, h.1], ?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨a, by simp, h⟩
    · obtain ⟨d, hd, he⟩ := ih.2 b hb
      exact ⟨d, List.mem_cons_of_mem _ hd, he⟩

private def valid (n : ℕ) (C : Cert) : Prop := ∀ e ∈ C, e.1.1 < n ∧ e.1.2 < n

private theorem valid_of_link {i : Inst} {C : Cert} (hi : WellFormed i)
    (hl : List.Forall₂ link i.2.1 C) : valid i.1 C := by
  intro e he
  have h : C.map Prod.fst = arcs i := (linked hl).1
  have hv := hi.1.2 e.1 (h ▸ List.mem_map_of_mem he)
  exact ⟨hv.1, hv.2.1⟩

private theorem joint {i : Inst} {C : Cert} (hi : WellFormed i)
    (hl : List.Forall₂ link i.2.1 C) (u v : Fin i.1) :
    amount C (fun e => e.2.1) u v + amount C (fun e => e.2.2) u v ≤ capacity i u v := by
  have hm : C.map Prod.fst = arcs i := (linked hl).1
  have nd : (C.map Prod.fst).Nodup := hm.symm ▸ hi.1.1
  by_cases ha : (u.val, v.val) ∈ C.map Prod.fst
  · obtain ⟨e, he, hk⟩ := List.mem_map.mp ha
    obtain ⟨a, h, hlink⟩ := (linked hl).2 e he
    rw [amount_mem nd _ he hk, amount_mem nd _ he hk]
    have eq := hlink.1.trans hk
    have hc := capacity_mem hi h
    rw [show a.1 = u.val from congrArg Prod.fst eq,
      show a.2.1 = v.val from congrArg Prod.snd eq] at hc
    exact hlink.2.trans_eq hc.symm
  · rw [amount_absent _ ha, amount_absent _ ha]
    exact Nat.zero_le _

private theorem totals {n : ℕ} {C : Cert} (hc : valid n C) (w : Entry → ℕ) (v : Fin n) :
    (∑ u, amount C w u v) = incoming C w v ∧ (∑ u, amount C w v u) = outgoing C w v := by
  induction C with
  | nil => simp [amount, incoming, outgoing, total]
  | cons e C ih =>
    obtain ⟨hx, hy⟩ := hc e (by simp)
    obtain ⟨hi, ho⟩ := ih (fun d hd => hc d (List.mem_cons_of_mem _ hd))
    have h₁ (u : Fin n) : (e.1 = (u.val, v.val)) ↔ (⟨e.1.1, hx⟩ : Fin n) = u ∧ e.1.2 = v.val := by
      simp [Prod.ext_iff, Fin.ext_iff]
    have h₂ (u : Fin n) : (e.1 = (v.val, u.val)) ↔ (⟨e.1.2, hy⟩ : Fin n) = u ∧ e.1.1 = v.val := by
      simp [Prod.ext_iff, Fin.ext_iff, and_comm]
    simp only [amount, incoming, outgoing, total, List.map_cons, List.sum_cons,
      Finset.sum_add_distrib] at hi ho ⊢
    rw [hi, ho]
    constructor
    · simp only [h₁, ite_and, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    · simp only [h₂, ite_and, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

-- A vertex outside the endpoint list has zero flow in both directions.
private theorem balanced_all {n : ℕ} {C : Cert} {t : Record} {w : Entry → ℕ}
    (hc : valid n C) : (∀ e ∈ C, balanced C w t e.1.1 ∧ balanced C w t e.1.2) ↔
      ∀ v : Fin n, balanced C w t v.val := by
  constructor
  · intro h v
    by_cases ha : ∃ e ∈ C, e.1.1 = v.val ∨ e.1.2 = v.val
    · obtain ⟨e, he, eq | eq⟩ := ha
      · rw [← eq]; exact (h e he).1
      · rw [← eq]; exact (h e he).2
    intro _ _
    have hz (u z : Fin n) (huz : u = v ∨ z = v) : amount C w u z = 0 := by
      apply amount_absent
      intro hm
      obtain ⟨e, he, eq⟩ := List.mem_map.mp hm
      apply ha
      refine ⟨e, he, ?_⟩
      rw [eq]
      rcases huz with rfl | rfl <;> simp
    rw [← (totals hc w v).1, ← (totals hc w v).2]
    exact Finset.sum_congr rfl fun u _ => (hz u v (.inr rfl)).trans (hz v u (.inl rfl)).symm
  · intro h e he
    exact ⟨h ⟨_, (hc e he).1⟩, h ⟨_, (hc e he).2⟩⟩

private theorem passes_iff {i : Inst} {C : Cert} {t : Record} {w : Entry → ℕ}
    (hc : valid i.1 C) (hs : t.1 < i.1) (ht : t.2.1 < i.1)
    (hb : ∀ u v : Fin i.1, amount C w u v ≤ capacity i u v) :
    passes C w t ↔ CommodityFlow i t (amount C w) := by
  rw [passes, balanced_all hc]
  simp only [CommodityFlow, MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted.IsFeasibleFlow,
    le_sub_iff_add_le, ← Nat.cast_sum, ← Nat.cast_add, Nat.cast_le, Nat.cast_inj,
    Nat.cast_nonneg, implies_true, true_and, hb, Fin.ext_iff, ne_eq,
    (totals hc w _).1, (totals hc w _).2, balanced]
  exact ⟨fun h => ⟨hs, ht, h⟩, fun ⟨_, _, h⟩ => h⟩

private theorem check_iff {i : Inst} {C : Cert} (hi : WellFormed i)
    (hl : List.Forall₂ link i.2.1 C) : check i C ↔
      CommodityFlow i i.2.2.1 (amount C fun e => e.2.1) ∧
      CommodityFlow i i.2.2.2 (amount C fun e => e.2.2) := by
  have hc := valid_of_link hi hl
  have h₁ := hi.2.2.1
  have h₂ := hi.2.2.2
  rw [check, and_iff_right hi, and_iff_right hl,
    passes_iff (i := i) hc h₁.1 h₁.2.1 (fun u v => (Nat.le_add_right _ _).trans (joint hi hl u v)),
    passes_iff (i := i) hc h₂.1 h₂.2.1 (fun u v => (Nat.le_add_left _ _).trans (joint hi hl u v))]

private theorem sound {i : Inst} {C : Cert} (h : check i C) :
    WellFormed i ∧ DirectedTwoCommodityIntegralFlowFeasible i :=
  ⟨h.1, _, _, joint h.1 h.2.1, (check_iff h.1 h.2.1).mp h⟩

private theorem complete {i : Inst} (hi : WellFormed i)
    (hf : DirectedTwoCommodityIntegralFlowFeasible i) : ∃ C, check i C := by
  obtain ⟨f, g, hcap, hf, hg⟩ := hf
  let make (k : ℕ × ℕ) : Entry := (k, if h : k.1 < i.1 ∧ k.2 < i.1 then
    (f ⟨k.1, h.1⟩ ⟨k.2, h.2⟩, g ⟨k.1, h.1⟩ ⟨k.2, h.2⟩) else (0, 0))
  let C := (arcs i).map make
  have hm : C.map Prod.fst = arcs i := by simp [C, List.map_map, Function.comp_def, make]
  have nd : (C.map Prod.fst).Nodup := hm.symm ▸ hi.1.1
  have hl : List.Forall₂ link i.2.1 C := by
    have hlink (a : Record) (ha : a ∈ i.2.1) : link a (make (key a)) := by
      have hv := hi.1.2 (key a) (List.mem_map_of_mem ha)
      refine ⟨rfl, ?_⟩
      simp only [make, dite_eq_left (And.intro hv.1 hv.2.1)]
      exact (hcap ⟨_, hv.1⟩ ⟨_, hv.2.1⟩).trans_eq (capacity_mem hi ha)
    change List.Forall₂ link i.2.1 ((i.2.1.map key).map make)
    rw [List.map_map, List.forall₂_map_right_iff]
    generalize i.2.1 = l at hlink ⊢
    induction l with
    | nil => exact .nil
    | cons a l ih => exact .cons (hlink a (by simp)) (ih fun b hb => hlink b (by simp [hb]))
  have readback (u v : Fin i.1) :
      amount C (fun e => e.2.1) u v = f u v ∧ amount C (fun e => e.2.2) u v = g u v := by
    by_cases ha : (u.val, v.val) ∈ arcs i
    · have he : make (u.val, v.val) ∈ C := List.mem_map_of_mem ha
      rw [amount_mem nd _ he rfl, amount_mem nd _ he rfl]
      simp [make, u.isLt, v.isLt]
    · have h := hcap u v
      rw [capacity_absent ha] at h
      rw [← hm] at ha
      rw [amount_absent _ ha, amount_absent _ ha]
      omega
  refine ⟨C, (check_iff hi hl).mpr ?_⟩
  rw [show (amount C fun e => e.2.1) = f from funext fun u => funext fun v => (readback u v).1,
    show (amount C fun e => e.2.2) = g from funext fun u => funext fun v => (readback u v).2]
  exact ⟨hf, hg⟩

/-! ### A linear bit bound, including inputs with noncanonical payloads -/

private theorem entry_length {s : Bits} {a : Record} {e : Entry} (hs : bitDecode s = some a)
    (he : link a e) : (bitEncode e).length ≤ 8 * s.length := by
  have bound {x : Bits} {n : ℕ} (h : bitDecode x = some n) : n.size ≤ x.length + 1 := by
    have hn := Cslib.Complexity.FramedCNF.length_normalizeNat_le x
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      BinaryNatEncoding.length_encodeNat, Option.some.inj h] at hn
    exact hn
  obtain ⟨u, v, c⟩ := a
  obtain ⟨k, f, g⟩ := e
  obtain ⟨rfl, hfg⟩ := he
  change f + g ≤ c at hfg
  have hf := Nat.size_le_size (show f ≤ c by omega)
  have hg := Nat.size_le_size (show g ≤ c by omega)
  obtain ⟨p, t, rfl, hu, ht⟩ := decoded_pair_parts hs
  obtain ⟨q, r, rfl, hv, hc⟩ := decoded_pair_parts ht
  have hp := bound hu
  have hq := bound hv
  have hr := bound hc
  change (delimit (delimit (encodeNat u) ++ encodeNat v) ++
    (delimit (encodeNat f) ++ encodeNat g)).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_encodeNat]
  omega

private theorem cert_length {x : Bits} {i : Inst} {C : Cert} (hx : bitDecode x = some i)
    (h : check i C) : (bitEncode C).length ≤ 8 * x.length := by
  obtain ⟨_, y, rfl, _, hy⟩ := decoded_pair_parts hx
  obtain ⟨s, _, rfl, hs, _⟩ := decoded_pair_parts hy
  suffices (bitEncode C).length ≤ 8 * s.length by
    simp only [List.length_append, length_delimit]; omega
  change (undelimitBlocks s).bind (List.mapM bitDecode) = some i.2.1 at hs
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hs
  rw [blocks_decode_sound hb]
  have hd := List.mapM_eq_some_iff_forall₂.mp hm
  have hl := h.2.1
  clear h hb hm
  generalize i.2.1 = l at hd hl
  induction hd generalizing C with
  | nil => cases hl; exact le_rfl
  | @cons b a bs as ha _ ih =>
    cases hl with
    | @cons _ e _ D he hd =>
      have hlen := ih hd
      have hentry := entry_length ha he
      change (delimit (bitEncode e) ++ bitEncode D).length ≤ _
      simp only [List.map_cons, List.flatten_cons, List.length_append, length_delimit]
      omega

/-! ### Membership on all bit strings -/

private def verify (r : Bits → Bool) (q : Bits × Bits) : Bool :=
  (bitDecode (α := Inst) q.1).isSome && (bitDecode (α := Cert) q.2).isSome &&
    r (delimit q.1 ++ q.2)

private theorem polyVerify {r : Bits → Bool} (hr : IsPolyTime r) : IsPolyTime (verify r) := by
  have h₂ := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have h₃ := polyDecodable_prod polyDecodable_nat h₂
  have hi : PolyDecodable Inst := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod (polyDecodable_list h₃) (polyDecodable_prod h₃ h₃))
  have hc : PolyDecodable Cert := polyDecodable_list (polyDecodable_prod h₂ h₂)
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hp := combine Bool.and (combine Bool.and (hi _ hx) (hc _ hw)) ((polyPack hx hw).comp hr)
  apply polyFromRaw hp
  rintro ⟨x, w⟩
  rw [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

/-- **DIRECTED TWO-COMMODITY INTEGRAL FLOW belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem directedTwoCommodityIntegralFlow_mem_NP :
    directedTwoCommodityIntegralFlowDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨r, hr, er⟩ := checkPoly
  refine ⟨Polynomial.C 8 * Polynomial.X, verify r, polyVerify hr, fun x => ?_⟩
  cases hx : bitDecode (α := Inst) x with
  | none => simp [directedTwoCommodityIntegralFlowDec, hx, verify]
  | some i =>
    simp only [directedTwoCommodityIntegralFlowDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hi, hf⟩
      obtain ⟨C, h⟩ := complete hi hf
      refine ⟨bitEncode C, by simpa using cert_length hx h, ?_⟩
      have hd := bitDecode_bitEncode C
      simp only [verify, hx, hd, Option.isSome_some, Bool.true_and]
      exact (er (unpack hx hd)).mpr h
    · rintro ⟨w, _, hw⟩
      cases hd : bitDecode (α := Cert) w with
      | none => simp [verify, hd] at hw
      | some C =>
        simp only [verify, hx, hd, Option.isSome_some, Bool.true_and] at hw
        exact sound ((er (unpack hx hd)).mp hw)

end MetaMathlibExt.Complexity.NPComplete.DirectedTwoCommodityIntegralFlow

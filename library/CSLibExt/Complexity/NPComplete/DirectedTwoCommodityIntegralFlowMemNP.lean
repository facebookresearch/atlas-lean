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
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# DIRECTED TWO-COMMODITY INTEGRAL FLOW belongs to NP

The certificate lists one pair of flows per arc, repeating its endpoints. The verifier
checks the records in lockstep, then sums the incoming and outgoing amounts at each
endpoint and at each sink. It never enumerates the vertices: their count is binary.

The verifier is a Boolean check on the decoded instance and certificate, and
`mem_NP_of_polyRaw` turns it into a verifier on bit strings. The statements `Reads` and
`Checks` concern polynomial-time maps and tests that are correct on every decodable payload,
canonical or not. To sum a weight over the selected records of a list, a frame loop writes
one number per record and the numbers are then added.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.DirectedTwoCommodityIntegralFlow

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
  (Bits polyConst polyDecode polyEncode)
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

public theorem Reads.inContext {f : α → β} (hf : Reads f) (γ : Type) [BitstringEncoding γ] :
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

/-- The sum of a polynomial-time readable list of naturals is readable in polynomial time. -/
theorem Reads.sum {f : α → List ℕ} (hf : Reads f) : Reads fun a => (f a).sum := by
  obtain ⟨_, h, e⟩ := hf
  obtain ⟨_, k, d⟩ := polyCanonical_list polyCanonical_nat
  obtain ⟨_, l, c⟩ := PolyRaw.listSum .id
  exact ⟨_, (h.comp k).comp l, fun hx => by
    simp only [Function.comp_apply, d _ _ (e hx), c, bitDecode_bitEncode]⟩

/-- The sum of two polynomial-time readable naturals is readable in polynomial time. -/
theorem Reads.add {f g : α → ℕ} (hf : Reads f) (hg : Reads g) :
    Reads fun a => f a + g a := by
  obtain ⟨_, h, e⟩ := hf
  obtain ⟨_, k, d⟩ := hg
  exact ⟨_, polyEncodeAdd h k, fun hx => by
    rw [Option.some.inj (e hx), Option.some.inj (d hx)]
    exact bitDecode_bitEncode _⟩

/-! ### Summing a field over selected records -/

/-- Sum the natural weights of the list entries satisfying a decidable predicate,
counting repetitions. -/
def total (xs : List β) (P : β → Prop) [DecidablePred P] (w : β → ℕ) : ℕ :=
  (xs.map fun b => if P b then w b else 0).sum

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
  -- The frame loop replaces every record by its contribution.
  let u (c b : Bits) : Bits := if p (delimit c ++ b) then w b else []
  let U (s : Bits) : Bits := afterFrame (afterFrame (afterFrame s)) ++
    delimit (u (firstFrame s) (firstFrame (afterFrame s)))
  have hA := polyAfterFrame
  have hb := hA.comp polyFirstFrame
  have hU : IsPolyTime U := polyAppend ((hA.comp hA).comp hA) ((polyIte
    ((polyPack polyFirstFrame hb).comp h) (hb.comp hw) (polyConst [])).comp polyDelimit)
  have hR (c b k o : Bits) : (U (loopState c b k o)).length ≤
      o.length + (Polynomial.C 2 * Polynomial.X + 3).eval (c.length + b.length + k.length) := by
    have := hl b
    simp only [U, u, loopState, firstFrame_delimit, afterFrame_delimit, List.length_append,
      length_delimit, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_ofNat]
    split
    · omega
    · rw [List.length_nil]; omega
  refine Reads.sum (f := fun a => (f a).map fun b => if P a b then W b else 0)
    ⟨_, (polyPack (polyDecode polyEncode) (polyPack hr (polyPack (polyConst [])
      (polyConst [])))).comp (polyFrameLoop hU _ hR), fun {x a} hx => ?_⟩
  obtain ⟨bs, hs, hm⟩ := Option.bind_eq_some_iff.mp (er hx)
  have key (cs : List Bits) (k : ℕ) (o : Bits) :
      foldFrames U x cs k o = o ++ ((cs.map (u x)).map delimit).flatten := by
    induction cs generalizing k o with
    | nil => simp [foldFrames]
    | cons c cs ih => simp [foldFrames, ih, U, loopState]
  change (undelimitBlocks (frameLoop U (loopState x (r x) [] []))).bind (List.mapM bitDecode) = _
  rw [blocks_decode_sound hs, frameLoop_frames, key, List.nil_append,
    undelimitBlocks_flatten_delimit, Option.bind_some, List.mapM_eq_some_iff_forall₂,
    List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  refine (List.mapM_eq_some_iff_forall₂.mp hm).imp fun b v hv => ?_
  simp only [u, e (unpack hx hv)]
  split
  · exact ew hv
  · rfl

end

/-! ### The sparse certificate and the checks it must pass -/

private abbrev Inst := DirectedTwoCommodityIntegralFlowInstance
public abbrev Record := ℕ × ℕ × ℕ
public abbrev Entry := (ℕ × ℕ) × (ℕ × ℕ)
public abbrev Cert := List Entry

public def key (a : Record) := (a.1, a.2.1)

private def link (a : Record) (e : Entry) : Prop :=
  key a = e.1 ∧ e.2.1 + e.2.2 ≤ a.2.2

public def incoming (C : Cert) (w : Entry → ℕ) (v : ℕ) := total C (fun e => e.1.2 = v) w
public def outgoing (C : Cert) (w : Entry → ℕ) (v : ℕ) := total C (fun e => e.1.1 = v) w

public def balanced (C : Cert) (w : Entry → ℕ) (t : Record) (v : ℕ) : Prop :=
  v ≠ t.1 → v ≠ t.2.1 → incoming C w v = outgoing C w v

public def passes (C : Cert) (w : Entry → ℕ) (t : Record) : Prop :=
  (∀ e ∈ C, balanced C w t e.1.1 ∧ balanced C w t e.1.2) ∧
    t.2.2 + outgoing C w t.2.1 ≤ incoming C w t.2.1

private def check (i : Inst) (C : Cert) : Prop :=
  WellFormed i ∧ List.Forall₂ link i.2.1 C ∧
    passes C (fun e => e.2.1) i.2.2.1 ∧ passes C (fun e => e.2.2) i.2.2.2

public theorem countKey (k : ℕ × ℕ) (l : List Record) :
    total l (fun a => key a = k) (fun _ => 1) = (l.map key).count k := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [total, List.map_cons, List.sum_cons, List.count_cons, beq_iff_eq] at ih ⊢
    rw [ih, add_comm]

section

variable {α : Type} [BitstringEncoding α]

public theorem Reads.pairEq {f g : α → ℕ × ℕ} (hf : Reads f) (hg : Reads g) :
    Checks fun a => f a = g a := by
  simpa only [Prod.ext_iff] using (hf.fst.eq hg.fst).and (hf.snd.eq hg.snd)

-- A flow field of an entry can be read without increasing its length.
public def Field (W : Entry → ℕ) : Prop :=
  ∃ w : Bits → Bits, IsPolyTime w ∧ (∀ b, (w b).length ≤ b.length + 1) ∧
    ∀ {b v}, bitDecode b = some v → bitDecode (w b) = some (W v)

public theorem checkPasses {C : α → Cert} {t : α → Record} {W : Entry → ℕ}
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

/-! ### Relating the sparse totals to flows on all pairs -/

public def amount {n : ℕ} (C : Cert) (w : Entry → ℕ) (u v : Fin n) :=
  total C (fun e => e.1 = (u.val, v.val)) w

public theorem amount_mem {n : ℕ} {C : Cert} (hd : (C.map Prod.fst).Nodup)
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

public theorem amount_absent {n : ℕ} {C : Cert} (w : Entry → ℕ) {u v : Fin n}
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

public def valid (n : ℕ) (C : Cert) : Prop := ∀ e ∈ C, e.1.1 < n ∧ e.1.2 < n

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

public theorem totals {n : ℕ} {C : Cert} (hc : valid n C) (w : Entry → ℕ) (v : Fin n) :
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
public theorem balanced_all {n : ℕ} {C : Cert} {t : Record} {w : Entry → ℕ}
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

/-! ### Membership in NP -/

private theorem length_cert {l : List Record} {C : Cert} (h : List.Forall₂ link l C) :
    (bitEncode C).length ≤ 3 * (bitEncode l).length := by
  induction h with
  | nil => exact le_rfl
  | @cons a e l C h _ ih =>
    have h₁ := Nat.size_le_size ((Nat.le_add_right _ _).trans h.2)
    have h₂ := Nat.size_le_size ((Nat.le_add_left _ _).trans h.2)
    simp only [PolyRaw.encode_cons, PolyRaw.encode_prod, List.length_append, length_delimit,
      BinaryNatEncoding.length_bitEncode, ← h.1, key] at ih ⊢
    omega

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum PolyRaw.zip

/-- **DIRECTED TWO-COMMODITY INTEGRAL FLOW belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem directedTwoCommodityIntegralFlow_mem_NP :
    directedTwoCommodityIntegralFlowDec ∈ Cslib.Complexity.NP := by
  classical
  have test : PolyRaw fun z : Inst × Cert => decide (check z.1 z.2) := by
    have zipped (l : List Record) (C : Cert) : List.Forall₂ link l C ↔
        l.length = C.length ∧ ∀ q ∈ l.zip C, link q.1 q.2 := by
      simp [List.forall₂_iff_zip]
    simp only [check, zipped, WellFormed, arcs, link, key, passes, balanced, incoming, outgoing,
      total, ← List.dedup_eq_self, ↓List.decide_forall_mem, Bool.decide_and, decide_implies,
      dite_eq_ite, ne_eq, ite_not, decide_not]
    fun_prop
  have c₂ := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have c₃ := polyCanonical_prod polyCanonical_nat c₂
  have d₂ := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have d₃ := polyDecodable_prod polyDecodable_nat d₂
  refine mem_NP_of_polyRaw
    (P := fun i => WellFormed i ∧ DirectedTwoCommodityIntegralFlowFeasible i)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod (polyCanonical_list c₃)
      (polyCanonical_prod c₃ c₃)))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod (polyDecodable_list d₃)
      (polyDecodable_prod d₃ d₃)))
    (polyCanonical_list (polyCanonical_prod c₂ c₂)) (polyDecodable_list (polyDecodable_prod d₂ d₂))
    (fun x => ?_) test (fun _ _ h => sound (of_decide_eq_true h))
    (Polynomial.C 3 * Polynomial.X) ?_
  · unfold directedTwoCommodityIntegralFlowDec
    cases bitDecode (α := Inst) x <;> simp
  · rintro i ⟨hi, hf⟩
    obtain ⟨C, h⟩ := complete hi hf
    have hC := length_cert h.2.1
    refine ⟨C, decide_eq_true h, ?_⟩
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, PolyRaw.encode_prod i,
      PolyRaw.encode_prod i.2, List.length_append, length_delimit]
    omega

end MetaMathlibExt.Complexity.NPComplete.DirectedTwoCommodityIntegralFlow

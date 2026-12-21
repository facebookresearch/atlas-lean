/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoMachineUnitNoWaitJobShopWeightedTardinessDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Forall2

/-!
# Two-machine unit-time no-wait job shop: NP membership for weighted tardiness

The verifier never enumerates the operations of a job. The first start and machine determine
which of two alternating tracks it uses, so only intervals on the same track must be disjoint.
In a schedule within budget, each positive-weight job finishes by its due date plus the budget.
Zero-weight jobs can be moved to disjoint blocks after that horizon.

A row contains `((suffix length, suffix cost), (first machine, start, finish),
(tardiness, cost), trace)`. The suffix length identifies the row even among repeated jobs.
The trace records pairs of a binary prefix of the tardiness and its product with the weight.
The verifier checks consecutive entries by zipping two shifted lists.
It checks each double-and-add step with the SUBSET-SUM verifier on three summands. All checks
operate on the given encoding, including inputs with noncanonical natural-number payloads.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoMachineUnitNoWaitJobShopWeightedTardiness

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Cslib.Complexity FramedCNF Karp

/-! ### Checking predicates on decoded data -/

private abbrev Bits := List Bool

section

variable {X A B : Type} [BitstringEncoding X] [BitstringEncoding A] [BitstringEncoding B]

-- A field can be extracted without requiring the input to be the canonical encoding.
private def Field (f : X → A) : Prop :=
  ∃ g : Bits → Bits, IsPolyTime g ∧ ∀ s x, bitDecode s = some x → bitDecode (g s) = some (f x)

private def Checks (P : X → Prop) : Prop :=
  ∃ g : Bits → Bool, IsPolyTime g ∧ ∀ s x, bitDecode s = some x → (g s = true ↔ P x)

private theorem rootField (X : Type) [BitstringEncoding X] : Field (fun x : X => x) :=
  ⟨id, ⟨Turing.idComputableInPolyTime bitEncode⟩, fun _ _ h => h⟩

private theorem fixed (a : A) : Field (fun _ : X => a) :=
  ⟨_, polyConst (bitEncode a), fun _ _ _ => bitDecode_bitEncode _⟩

private theorem Field.left {f : X → A × B} (h : Field f) : Field (fun x => (f x).1) := by
  obtain ⟨g, hg, H⟩ := h
  exact ⟨_, hg.comp polyFirstFrame, fun s x e => (decode_pair_fields (H s x e)).1⟩

private theorem Field.right {f : X → A × B} (h : Field f) : Field (fun x => (f x).2) := by
  obtain ⟨g, hg, H⟩ := h
  exact ⟨_, hg.comp polyAfterFrame, fun s x e => (decode_pair_fields (H s x e)).2⟩

private theorem Checks.both {P Q : X → Prop} (p : Checks P) (q : Checks Q) :
    Checks (fun x => P x ∧ Q x) := by
  obtain ⟨_, hp, ep⟩ := p
  obtain ⟨_, hq, eq⟩ := q
  exact ⟨_, IsPolyTime.combine Bool.and hp hq, fun s x h => by simp [ep s x h, eq s x h]⟩

private theorem Checks.either {P Q : X → Prop} (p : Checks P) (q : Checks Q) :
    Checks (fun x => P x ∨ Q x) := by
  obtain ⟨_, hp, ep⟩ := p
  obtain ⟨_, hq, eq⟩ := q
  exact ⟨_, IsPolyTime.combine Bool.or hp hq, fun s x h => by simp [ep s x h, eq s x h]⟩

private theorem Checks.neg {P : X → Prop} (p : Checks P) : Checks (fun x => ¬P x) := by
  obtain ⟨_, hp, ep⟩ := p
  exact ⟨_, polyNotB hp, fun s x h => by simp [← ep s x h]⟩

private theorem Field.nat {f : X → ℕ} (h : Field f) :
    ∃ g : Bits → Bits, IsPolyTime g ∧ ∀ s x, bitDecode s = some x → encodeNat (f x) = g s := by
  obtain ⟨g, hg, H⟩ := h
  refine ⟨_, hg.comp NormalizeMachine.isPolyTime_normalizeNat, fun s x hs => ?_⟩
  rw [Function.comp_apply, normalizeNat_eq_encode_decode, (Option.some.inj (H s x hs) :
    decodeNat (g s) = f x)]

private theorem Field.eq {f g : X → ℕ} (a : Field f) (b : Field g) :
    Checks (fun x => f x = g x) := by
  obtain ⟨_, ha, ea⟩ := a
  obtain ⟨_, hb, eb⟩ := b
  exact ⟨_, polyNatEq ha hb, fun s x h => by
    rw [decide_eq_true_eq, Option.some.inj (ea s x h), Option.some.inj (eb s x h)]⟩

private theorem Field.lt {f g : X → ℕ} (a : Field f) (b : Field g) :
    Checks (fun x => f x < g x) := by
  obtain ⟨_, ha, ea⟩ := a
  obtain ⟨_, hb, eb⟩ := b
  exact ⟨_, polyNatLt ha hb, fun s x h => by
    rw [decide_eq_true_eq, Option.some.inj (ea s x h), Option.some.inj (eb s x h)]⟩

private theorem Field.odd {f : X → ℕ} (a : Field f) : Checks (fun x => f x % 2 = 1) := by
  obtain ⟨_, ha, ea⟩ := a.nat
  exact ⟨_, polyHead ha, fun s x h => by
    rw [← ea s x h, SSVerify.headD_encodeNat, decide_eq_true_eq]⟩

-- A single gate covers a binary digit step of both the multiplier and the product.
private theorem gate {a b c d : X → ℕ} (ha : Field a) (hb : Field b) (hc : Field c)
    (hd : Field d) : Checks (fun x => a x + b x + c x = d x) := by
  obtain ⟨_, pa, ea⟩ := ha.nat
  obtain ⟨_, pb, eb⟩ := hb.nat
  obtain ⟨_, pc, ec⟩ := hc.nat
  obtain ⟨_, pd, ed⟩ := hd.nat
  have nums := polyPack pd (polyPack pa (polyPack pb (pc.comp polyDelimit)))
  refine ⟨_, (polyPair nums (polyConst [true, true, true])).comp isPolyTime_ssCheck, ?_⟩
  intro s x h
  simp only [Function.comp_apply, ← ea s x h, ← eb s x h, ← ec s x h, ← ed s x h]
  simpa [encodeSS, SSVerify.pick, add_assoc] using
    SSVerify.ssCheck_encode [a x, b x, c x] (d x) [true, true, true]

private theorem pack_some {u v : Bits} {a : A} {b : B} (ha : bitDecode u = some a)
    (hb : bitDecode v = some b) : bitDecode (delimit u ++ v) = some (a, b) := by
  have ok : (bitDecode (α := A × B) (delimit u ++ v)).isSome := by
    simp [decode_pair_isSome, undelimit_delimit, ha, hb]
  obtain ⟨⟨i, j⟩, h⟩ := Option.isSome_iff_exists.mp ok
  have e := decode_pair_fields h
  simp only [firstFrame_delimit, afterFrame_delimit, ha, hb, Option.some.injEq] at e
  rw [h, e.1, e.2]

private theorem Checks.every {f : X → List A} {P : X → A → Prop} (hf : Field f)
    (hp : Checks (fun q : X × A => P q.1 q.2)) : Checks (fun x => ∀ a ∈ f x, P x a) := by
  classical
  obtain ⟨g, hg, eg⟩ := hf
  obtain ⟨p, h, e⟩ := hp
  let r := fun c a => p (delimit c ++ a)
  have hr := polyAllF (P := r) ((polyPack polyFirstFrame polyAfterFrame).comp h)
    (show IsPolyTime (fun s : Bits => s) from ⟨Turing.idComputableInPolyTime bitEncode⟩) hg
  refine ⟨_, hr, fun s x hs => ?_⟩
  rw [allF_decode (Q := fun a => decide (P x a)) (eg s x hs)]
  · simp
  · intro v a hv
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact e _ _ (pack_some hs hv)

private theorem Checks.zip {f : X → List A} {g : X → List B} {P : X → A → B → Prop}
    (hf : Field f) (hg : Field g) (hp : Checks (fun q : X × A × B => P q.1 q.2.1 q.2.2)) :
    Checks (fun x => List.Forall₂ (P x) (f x) (g x)) := by
  classical
  obtain ⟨_, pf, ef⟩ := hf
  obtain ⟨_, pg, eg⟩ := hg
  obtain ⟨p, h, e⟩ := hp
  let r := fun c a b => p (delimit c ++ (delimit a ++ b))
  have hr := polyAll2 (P := r) ((polyPack polyFirstFrame (polyPack
    (polyAfterFrame.comp polyFirstFrame) (polyAfterFrame.comp polyAfterFrame))).comp h)
    (show IsPolyTime (fun s : Bits => s) from ⟨Turing.idComputableInPolyTime bitEncode⟩) pf pg
  refine ⟨_, hr, fun s x hs => ?_⟩
  rw [all2_decode (Q := fun a b => decide (P x a b)) (ef s x hs) (eg s x hs)]
  · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.forall₂_iff_zip]
    exact and_congr_right fun _ => ⟨fun k _ _ hab => k _ hab, fun k ⟨_, _⟩ hab => k hab⟩
  · intro u v a b hu hv
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact e _ _ (pack_some hs (pack_some hu hv))

-- Extract both lists needed for a sequence of adjacent transitions, with prescribed endpoints.
private theorem shifted {f : X → A} {g : X → List A} (hf : Field f) (hg : Field g) (z : A) :
    Field (fun x => f x :: g x) ∧ Field (fun x => g x ++ [z]) := by
  obtain ⟨u, pu, eu⟩ := hf
  obtain ⟨v, pv, ev⟩ := hg
  refine ⟨⟨_, polyPack pu pv, ?_⟩, ⟨_, polyAppend pv (polyConst (delimit (bitEncode z))), ?_⟩⟩
  all_goals
    intro s x h
    have hv : (undelimitBlocks (v s)).bind (List.mapM bitDecode) = some (g x) := ev s x h
    obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hv
    have hv' := blocks_decode_sound hb
  · have he : delimit (u s) ++ v s = ((u s :: bs).map delimit).flatten := by rw [hv']; rfl
    change (undelimitBlocks _).bind (List.mapM bitDecode) = _
    rw [he, undelimitBlocks_flatten_delimit]
    simp [List.mapM_cons, hm, eu s x h]
  · have he : v s ++ delimit (bitEncode z) = ((bs ++ [bitEncode z]).map delimit).flatten := by
      simp [hv']
    change (undelimitBlocks _).bind (List.mapM bitDecode) = _
    rw [he, undelimitBlocks_flatten_delimit]
    simp [List.mapM_append, hm, bitDecode_bitEncode]

end

/-! ### Certificate format and tests -/

private abbrev Inst := TwoMachineUnitNoWaitJobShopWeightedTardinessInstance
private abbrev Job := ℕ × ℕ × ℕ × ℕ
private abbrev Digit := ℕ × ℕ
private abbrev Slot := ℕ × ℕ × ℕ
private abbrev Detail := Slot × Digit × List Digit
private abbrev Row := (ℕ × ℕ) × Detail

-- Moving from right to left, read one more binary digit of the tardiness.
private def DigitStep (w : ℕ) (a b : Digit) : Prop :=
  (b.1 + b.1 = a.1 ∧ b.2 + b.2 = a.2) ∨
  (b.1 + b.1 + 1 = a.1 ∧ b.2 + b.2 + w = a.2)

private def Product (w : ℕ) (a : Digit) (l : List Digit) : Prop :=
  List.Forall₂ (DigitStep w) (a :: l) (l ++ [(0, 0)])

-- The first two fields of a row count jobs and sum costs from this row to the end.
private def blank : Row := ((0, 0), (0, 0, 0), (0, 0), [])

private def Link (a b : Row) : Prop :=
  a.1.1 = 0 ∨ (b.1.1 + 1 = a.1.1 ∧ a.2.2.1.2 + b.1.2 = a.1.2)

private def Ledger (l : List Row) : Prop := List.Forall₂ Link (blank :: l) (l ++ [blank])

private def Valid (K : ℕ) (j : Job) (a : Row) : Prop :=
  (j.1 = 1 ∨ j.1 = 2) ∧ 0 < j.2.1 ∧ 0 < a.1.1 ∧ ¬K < a.1.2 ∧
  a.2.1.1 = j.1 ∧ a.2.1.2.1 + j.2.1 = a.2.1.2.2 ∧
  ((¬j.2.2.1 < a.2.1.2.2 ∧ a.2.2.1.1 = 0) ∨ j.2.2.1 + a.2.2.1.1 = a.2.1.2.2) ∧
  Product j.2.2.2 a.2.2.1 a.2.2.2

private def SameTrack (a b : Slot) : Prop :=
  a.1 = b.1 ↔ (a.2.1 % 2 = 1 ↔ b.2.1 % 2 = 1)

private def Separate (a b : Slot) : Prop :=
  ¬b.2.1 < a.2.2 ∨ ¬a.2.1 < b.2.2 ∨ ¬SameTrack a b

private def Accept (i : Inst) (l : List Row) : Prop :=
  List.Forall₂ (Valid i.2) i.1 l ∧ Ledger l ∧
    ∀ a ∈ l, ∀ b ∈ l, a.1.1 = b.1.1 ∨ Separate a.2.1 b.2.1

private theorem Checks.iff {X : Type} [BitstringEncoding X] {P Q : X → Prop}
    (p : Checks P) (q : Checks Q) : Checks (fun x => P x ↔ Q x) := by
  have h := (p.both q).either (p.neg.both q.neg)
  convert h using 2 with x
  tauto

private theorem checkProduct {X : Type} [BitstringEncoding X] {w : X → ℕ} {a : X → Digit}
    {l : X → List Digit} (hw : Field w) (ha : Field a) (hl : Field l) :
    Checks (fun x => Product (w x) (a x) (l x)) := by
  obtain ⟨u, v⟩ := shifted ha hl (0, 0)
  refine Checks.zip (P := fun x => DigitStep (w x)) u v ?_
  have q := rootField (X × Digit × Digit)
  have p := q.right.left
  have r := q.right.right
  obtain ⟨g, pg, eg⟩ := hw
  have weight : Field (fun s : X × Digit × Digit => w s.1) :=
    ⟨_, polyFirstFrame.comp pg, fun _ _ h => eg _ _ (decode_pair_fields h).1⟩
  exact ((gate r.left r.left (fixed 0) p.left).both (gate r.right r.right (fixed 0) p.right)).either
    ((gate r.left r.left (fixed 1) p.left).both (gate r.right r.right weight p.right))

private theorem checkAccept : Checks (fun q : Inst × List Row => Accept q.1 q.2) := by
  have q := rootField (Inst × List Row)
  obtain ⟨u, v⟩ := shifted (fixed blank) q.right blank
  refine Checks.both (Checks.zip (P := fun x => Valid x.1.2) q.left.left q.right ?_)
    (Checks.both (Checks.zip (P := fun _ => Link) u v ?_)
      (Checks.every (P := fun x a => ∀ b ∈ x.2, a.1.1 = b.1.1 ∨ Separate a.2.1 b.2.1) q.right ?_))
  · have r := rootField ((Inst × List Row) × Job × Row)
    have j := r.right.left
    have a := r.right.right
    have s := a.right.left
    have t := a.right.right.left
    exact ((j.left.eq (fixed 1)).either (j.left.eq (fixed 2))).both <|
      ((fixed 0).lt j.right.left).both <| ((fixed 0).lt a.left.left).both <|
      (r.left.left.right.lt a.left.right).neg.both <| (s.left.eq j.left).both <|
      (gate s.right.left j.right.left (fixed 0) s.right.right).both <|
      (((j.right.right.left.lt s.right.right).neg.both (t.left.eq (fixed 0))).either
        (gate j.right.right.left t.left (fixed 0) s.right.right)).both <|
      checkProduct j.right.right.right t a.right.right.right
  · have r := (rootField ((Inst × List Row) × Row × Row)).right
    exact (r.left.left.left.eq (fixed 0)).either <|
      (gate r.right.left.left (fixed 1) (fixed 0) r.left.left.left).both <|
      gate r.left.right.right.left.right r.right.left.right (fixed 0) r.left.left.right
  · have r := rootField ((Inst × List Row) × Row)
    refine Checks.every (P := fun x b => x.2.1.1 = b.1.1 ∨ Separate x.2.2.1 b.2.1) r.left.right ?_
    have z := rootField (((Inst × List Row) × Row) × Row)
    have a := z.left.right.right.left
    have b := z.right.right.left
    exact (z.left.right.left.left.eq z.right.left.left).either <|
      (b.right.left.lt a.right.right).neg.either <| (a.right.left.lt b.right.right).neg.either <|
      ((a.left.eq b.left).iff (a.right.left.odd.iff b.right.left.odd)).neg

private theorem verifier : ∃ V : Bits × Bits → Bool, IsPolyTime V ∧ ∀ x w,
    V (x, w) = true ↔ ∃ i l, bitDecode x = some i ∧ bitDecode w = some l ∧ Accept i l := by
  obtain ⟨p, hp, ep⟩ := checkAccept
  have n := polyDecodable_nat
  have d := polyDecodable_prod n n
  have s := polyDecodable_prod n d
  have hi : PolyDecodable Inst := polyDecodable_prod (polyDecodable_list (polyDecodable_prod n s)) n
  have hl : PolyDecodable (List Row) := polyDecodable_list (polyDecodable_prod d
    (polyDecodable_prod s (polyDecodable_prod d (polyDecodable_list d))))
  have raw : IsPolyTime unframeBits := polyBlocks _ _ _
  have h := (polyPack (polyFirstFrame.comp raw) (polyAfterFrame.comp raw)).comp
    (IsPolyTime.combine Bool.and ((polyDecodable_prod hi hl) _
      (show IsPolyTime (fun s : Bits => s) from ⟨Turing.idComputableInPolyTime bitEncode⟩)) hp)
  let V := fun q : Bits × Bits => (bitDecode (α := Inst × List Row)
    (delimit q.1 ++ q.2)).isSome && p (delimit q.1 ++ q.2)
  refine ⟨V, polyFromRaw h ?_, ?_⟩
  · rintro ⟨x, w⟩
    have e : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
    simp only [e, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
      unframeBits_encode, V]
  · intro x w
    simp only [V, Bool.and_eq_true, Option.isSome_iff_exists]
    constructor
    · rintro ⟨⟨⟨i, l⟩, h⟩, h'⟩
      have e := decode_pair_fields h
      simp only [firstFrame_delimit, afterFrame_delimit] at e
      exact ⟨i, l, e.1, e.2, (ep _ _ h).mp h'⟩
    · rintro ⟨i, l, hi, hl, h⟩
      have e := pack_some hi hl
      exact ⟨⟨_, e⟩, (ep _ _ e).mpr h⟩

/-! ### Correctness of the two kinds of traces -/

private theorem product_sound {w : ℕ} {a : Digit} {l : List Digit} (h : Product w a l) :
    a.2 = w * a.1 := by
  induction l generalizing a with
  | nil =>
    obtain ⟨h, _⟩ := List.forall₂_cons.mp h
    rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> simp [← h₁, ← h₂]
  | cons b l ih =>
    obtain ⟨h, h'⟩ := List.forall₂_cons.mp h
    rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> simp [← h₁, ← h₂, ih h', Nat.mul_add]

private theorem product_trace (w t : ℕ) : ∃ l, Product w (t, w * t) l ∧ l.length ≤ t.size ∧
    ∀ d ∈ l, d.1 ≤ t ∧ d.2 ≤ w * t := by
  induction t using Nat.binaryRec' with
  | zero => exact ⟨[], .cons (.inl ⟨rfl, by simp⟩) .nil, by simp⟩
  | bit b t hb ih =>
    obtain ⟨l, hl, hn, hd⟩ := ih
    have ht : t < Nat.bit b t := by
      cases b <;> simp only [Nat.bit_false, Nat.bit_true] <;> grind
    have hw := Nat.mul_le_mul_left w ht.le
    refine ⟨(t, w * t) :: l, .cons ?_ hl, ?_, ?_⟩
    · cases b
      · left; simp [two_mul, Nat.mul_add]
      · right; simp [two_mul, Nat.mul_add]
    · rw [Nat.size_bit (by omega)]
      exact Nat.succ_le_succ hn
    · intro d h
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨ht.le, hw⟩
      · exact ⟨(hd d h).1.trans ht.le, (hd d h).2.trans hw⟩

private def charge (d : Detail) : ℕ := d.2.1.2

private def book : List Detail → List Row
  | [] => []
  | d :: l => ((l.length + 1, charge d + (l.map charge).sum), d) :: book l

private theorem ledger_cons (a : Row) (l : List Row) :
    Ledger (a :: l) ↔ Link a (l.headD blank) ∧ Ledger l := by
  cases l <;> simp [Ledger, List.forall₂_cons, Link, blank]

private theorem book_head (l : List Detail) :
    ((book l).headD blank).1 = (l.length, (l.map charge).sum) := by
  cases l <;> rfl

private theorem ledger_book (l : List Detail) : Ledger (book l) := by
  induction l with
  | nil => exact .cons (.inl rfl) .nil
  | cons d l ih =>
    rw [book, ledger_cons]
    exact ⟨.inr (by rw [book_head]; exact ⟨rfl, rfl⟩), ih⟩

private theorem book_unique {l : List Row} (h : Ledger l) (hp : ∀ a ∈ l, 0 < a.1.1) :
    book (l.map Prod.snd) = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := (ledger_cons a l).mp h
    have e := ih hl (fun b hb => hp b (List.mem_cons_of_mem _ hb))
    have hs := book_head (l.map Prod.snd)
    rw [e] at hs
    obtain ⟨h₁, h₂⟩ := ha.resolve_left (hp a List.mem_cons_self).ne'
    rw [hs] at h₁ h₂
    rw [List.map_cons, book, e]
    exact congrArg (· :: l) (Prod.ext (Prod.ext h₁ h₂) rfl)

private theorem book_length (l : List Detail) : (book l).length = l.length := by
  induction l <;> simp_all [book]

private theorem book_at (l : List Detail) (j : ℕ) (hj : j < (book l).length) :
    (book l)[j].2 = l[j]'(by rwa [book_length] at hj) ∧
    (book l)[j].1.1 = l.length - j ∧ (book l)[j].1.2 ≤ (l.map charge).sum := by
  induction l generalizing j with
  | nil => simp [book] at hj
  | cons d l ih =>
    cases j with
    | zero => exact ⟨rfl, rfl, le_rfl⟩
    | succ j =>
      obtain ⟨a, b, c⟩ := ih j (by simpa [book] using hj)
      simp only [book, List.getElem_cons_succ, List.length_cons, List.map_cons, List.sum_cons]
      exact ⟨a, by omega, by omega⟩

private theorem book_ofFn {n : ℕ} (d : Fin n → Detail) (j : Fin n) :
    let a := (book (List.ofFn d))[j.val]'(by simp [book_length])
    a.2 = d j ∧ a.1.1 = n - j.val ∧ a.1.2 ≤ ∑ k, charge (d k) := by
  simpa [List.map_ofFn, List.sum_ofFn, Function.comp_def] using
    book_at (List.ofFn d) j.val (by simp [book_length])

/-! ### The two tracks of the job shop -/

private def Fits (j : Job) (s : Slot) : Prop :=
  (j.1 = 1 ∨ j.1 = 2) ∧ 0 < j.2.1 ∧ s.1 = j.1 ∧ s.2.1 + j.2.1 = s.2.2

private def penalty (j : Job) (s : Slot) : ℕ := j.2.2.2 * (s.2.2 - j.2.2.1)

private def Plan (i : Inst) (s : Fin i.1.length → Slot) : Prop :=
  (∀ j, Fits (i.1.get j) (s j)) ∧ (∀ j k, j ≠ k → Separate (s j) (s k)) ∧
    ∑ j, penalty (i.1.get j) (s j) ≤ i.2

private theorem track {i : Inst} {s : Fin i.1.length → Slot}
    (hs : ∀ j, Fits (i.1.get j) (s j)) (o p : Operation i)
    (ht : (s o.1).2.1 + o.2.val = (s p.1).2.1 + p.2.val) :
    SameTrack (s o.1) (s p.1) ↔ machine i o = machine i p := by
  obtain ⟨ho, _, eo, _⟩ := hs o.1
  obtain ⟨hp, _, ep, _⟩ := hs p.1
  unfold SameTrack machine
  rw [eo, ep]
  split_ifs <;> omega

private theorem realize {i : Inst} {s : Fin i.1.length → Slot} (h : Plan i s) :
    WellFormed i ∧ TwoMachineUnitNoWaitJobShopWeightedTardinessFeasible i := by
  obtain ⟨hs, hd, hk⟩ := h
  refine ⟨?_, fun o => (s o.1).2.1 + o.2.val, ?_, ?_, fun j => (s j).2.2, ?_, hk⟩
  · intro a ha
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp ha
    exact ⟨(hs j).1, (hs j).2.1⟩
  · rintro ⟨j, a⟩ ⟨k, b⟩ hne hm
    change (s j).2.1 + a.val + 1 ≤ (s k).2.1 + b.val ∨
      (s k).2.1 + b.val + 1 ≤ (s j).2.1 + a.val
    by_cases ht : (s j).2.1 + a.val = (s k).2.1 + b.val
    · by_cases hj : j = k
      · subst k
        exact (hne (by rw [show a = b from Fin.ext (by omega)])).elim
      have htr := (track hs ⟨j, a⟩ ⟨k, b⟩ ht).mpr hm
      have ha := (hs j).2.2.2
      have hb := (hs k).2.2.2
      rcases hd j k hj with hx | hx | hx
      · omega
      · omega
      · exact (hx htr).elim
    · omega
  · intro j a b hb
    exact (congrArg ((s j).2.1 + ·) hb).trans (Nat.add_assoc _ _ _).symm
  · intro j a ha
    change (s j).2.2 = (s j).2.1 + a.val + 1
    rw [Nat.add_assoc, ha, (hs j).2.2.2]

private theorem extract {i : Inst} (hw : WellFormed i)
    (h : TwoMachineUnitNoWaitJobShopWeightedTardinessFeasible i) : ∃ s, Plan i s := by
  obtain ⟨σ, hd, hn, C, hc, hk⟩ := h
  have hw' := fun j => hw _ (i.1.get_mem j)
  let S := fun j => σ ⟨j, ⟨0, (hw' j).2⟩⟩
  have atTime (j) (a : Fin (i.1.get j).2.1) : σ ⟨j, a⟩ = S j + a.val := by
    obtain ⟨a, ha⟩ := a
    induction a with
    | zero => rfl
    | succ a ih =>
      rw [hn j ⟨a, by omega⟩ _ rfl, ih]
      rfl
  let s : Fin i.1.length → Slot := fun j => ((i.1.get j).1, S j, C j)
  have hs (j) : Fits (i.1.get j) (s j) := by
    have hp := (hw' j).2
    let a : Fin (i.1.get j).2.1 := ⟨(i.1.get j).2.1 - 1, by omega⟩
    have ha : a.val + 1 = (i.1.get j).2.1 := Nat.sub_add_cancel hp
    refine ⟨(hw' j).1, hp, rfl, ?_⟩
    change S j + _ = C j
    rw [hc j a ha, atTime, Nat.add_assoc, ha]
  refine ⟨s, hs, ?_, hk⟩
  intro j k hj
  unfold Separate
  by_contra! hover
  obtain ⟨h₁, h₂, htr⟩ := hover
  let t := max (S j) (S k)
  have ej : S j + (i.1.get j).2.1 = C j := (hs j).2.2.2
  have ek : S k + (i.1.get k).2.1 = C k := (hs k).2.2.2
  have pj := (hw' j).2
  have pk := (hw' k).2
  dsimp only [s] at h₁ h₂
  let a : Fin (i.1.get j).2.1 := ⟨t - S j, by dsimp only [t]; omega⟩
  let b : Fin (i.1.get k).2.1 := ⟨t - S k, by dsimp only [t]; omega⟩
  have ht : S j + a.val = S k + b.val := by dsimp [a, b, t]; omega
  have hh := hd ⟨j, a⟩ ⟨k, b⟩ (fun e => hj (congrArg Sigma.fst e))
    ((track hs _ _ ht).mp htr)
  rw [atTime, atTime, ht] at hh
  omega

private theorem sound {i : Inst} {l : List Row} (h : Accept i l) :
    WellFormed i ∧ TwoMachineUnitNoWaitJobShopWeightedTardinessFeasible i := by
  obtain ⟨hv, hl, hd⟩ := h
  obtain ⟨hlen, hv⟩ := List.forall₂_iff_get.mp hv
  let r := fun j : Fin i.1.length => l[j.val]'(by omega)
  have vr (j) : Valid i.2 (i.1.get j) (r j) := hv j.val j.isLt (by omega)
  have hall (a : Row) (ha : a ∈ l) : 0 < a.1.1 ∧ a.1.2 ≤ i.2 := by
    obtain ⟨⟨j, hj⟩, rfl⟩ := List.mem_iff_get.mp ha
    have e := vr ⟨j, by omega⟩
    exact ⟨e.2.2.1, le_of_not_gt e.2.2.2.1⟩
  have he := book_unique hl (fun a ha => (hall a ha).1)
  have index (j) : (r j).1.1 = l.length - j.val := by
    have ht : j.val < (book (l.map Prod.snd)).length := by rw [he]; omega
    have e := (book_at (l.map Prod.snd) j.val ht).2.1
    simpa only [he, List.length_map] using e
  have total : ((l.map Prod.snd).map charge).sum ≤ i.2 := by
    have e := book_head (l.map Prod.snd)
    rw [he] at e
    apply le_trans (le_of_eq (congrArg Prod.snd e).symm)
    cases l with
    | nil => exact Nat.zero_le _
    | cons a l => exact (hall a List.mem_cons_self).2
  refine realize (s := fun j => (r j).2.1) ⟨?_, ?_, ?_⟩
  · intro j
    obtain ⟨a, b, _, _, c, d, _⟩ := vr j
    exact ⟨a, b, c, d⟩
  · intro j k hj
    apply (hd (r j) (List.getElem_mem _) (r k) (List.getElem_mem _)).resolve_left
    rw [index, index]
    exact fun e => hj (Fin.ext (by omega))
  · have er : List.ofFn r = l := by
      apply List.ext_getElem
      · simp [hlen]
      · intro j h₁ h₂
        rw [List.getElem_ofFn]
    rw [← er, List.map_ofFn, List.map_ofFn, List.sum_ofFn] at total
    apply le_trans (le_of_eq (Finset.sum_congr rfl ?_)) total
    intro j _
    obtain ⟨_, _, _, _, _, _, ht, hp⟩ := vr j
    have e : (r j).2.2.1.1 = (r j).2.1.2.2 - (i.1.get j).2.2.1 := by omega
    exact (product_sound hp |>.trans (congrArg ((i.1.get j).2.2.2 * ·) e)).symm

/-! ### Bounding the schedule without expanding operation counts -/

private theorem input_bounds {x : Bits} {i : Inst} (hx : bitDecode x = some i) :
    i.1.length ≤ x.length ∧ i.2 < 2 ^ (x.length + 1) ∧
    ∀ j : Fin i.1.length, (i.1.get j).2.1 < 2 ^ (x.length + 1) ∧
      (i.1.get j).2.2.1 < 2 ^ (x.length + 1) := by
  have width {p : Bits} {n : ℕ} (h : bitDecode p = some n) : n.size ≤ p.length + 1 := by
    have e := length_normalizeNat_le p
    rw [normalizeNat_eq_encode_decode, BinaryNatEncoding.length_encodeNat,
      (Option.some.inj h : decodeNat p = n)] at e
    exact e
  obtain ⟨u, v, rfl, hu, hv⟩ := decoded_pair_parts hx
  let f := fun j : Job => max j.2.1.size j.2.2.1.size
  have hsum : (i.1.map f).sum ≤ u.length := by
    apply sum_le_of_decode f _ hu
    intro p j h
    obtain ⟨_, _, rfl, _, h⟩ := decoded_pair_parts h
    obtain ⟨_, _, rfl, hn, h⟩ := decoded_pair_parts h
    obtain ⟨_, _, rfl, hd, _⟩ := decoded_pair_parts h
    have hn' := width hn
    have hd' := width hd
    simp only [f, List.length_append, length_delimit]
    exact max_le (hn'.trans (by omega)) (hd'.trans (by omega))
  have hl := decoded_list_length_le hu
  have hk := width hv
  rw [List.length_append, length_delimit]
  refine ⟨by omega, Nat.size_le.mp (by omega), fun j => ?_⟩
  have hj := (List.single_le_sum (fun _ _ => Nat.zero_le _) _
    (List.mem_map_of_mem (f := f) (i.1.get_mem j))).trans hsum
  dsimp only [f] at hj
  exact ⟨Nat.size_le.mp (by omega), Nat.size_le.mp (by omega)⟩

-- Job j of weight zero gets its own block numbered j+1, beyond all positive-weight jobs.
private theorem short_plan {x : Bits} {i : Inst} (hx : bitDecode x = some i)
    {s : Fin i.1.length → Slot} (hs : Plan i s) :
    ∃ r, Plan i r ∧ ∀ j, (r j).2.2 ≤ 2 ^ (x.length + 2) * 2 ^ (x.length + 2) := by
  obtain ⟨hf, hd, hk⟩ := hs
  obtain ⟨hn, hK, hi⟩ := input_bounds hx
  let B := 2 ^ (x.length + 2)
  have hB : B = 2 ^ (x.length + 1) * 2 := pow_succ _ _
  have bn : x.length + 1 < B := by
    have := Nat.lt_two_pow_self (n := x.length + 1)
    omega
  have finish (j) (h : (i.1.get j).2.2.2 ≠ 0) : (s j).2.2 ≤ B := by
    have hcost := (Finset.single_le_sum (f := fun j => penalty (i.1.get j) (s j))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans hk
    have ht := (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h)).trans hcost
    have := (hi j).2
    omega
  let start := fun j : Fin i.1.length => (j.val + 1) * B
  let r := fun j => if (i.1.get j).2.2.2 = 0 then
    ((i.1.get j).1, start j, start j + (i.1.get j).2.1) else s j
  have late (j) : B ≤ start j := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have before (j k : Fin i.1.length) (h : j.val < k.val) :
      start j + (i.1.get j).2.1 ≤ start k := by
    have e := Nat.mul_le_mul_right B (Nat.succ_le_succ h)
    rw [Nat.succ_mul] at e
    have := (hi j).1
    exact le_trans (Nat.add_le_add_left (show (i.1.get j).2.1 ≤ B by omega) _) e
  refine ⟨r, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro j
    dsimp only [r]
    split
    · exact ⟨(hf j).1, (hf j).2.1, rfl, rfl⟩
    · exact hf j
  · intro j k ne
    dsimp only [r]
    split <;> rename_i hj <;> split <;> rename_i hkk
    · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne ne) with h | h
      · exact .inl (not_lt.mpr (before j k h))
      · exact .inr (.inl (not_lt.mpr (before k j h)))
    · exact .inr (.inl (not_lt.mpr ((finish k hkk).trans (late j))))
    · exact .inl (not_lt.mpr ((finish j hj).trans (late k)))
    · exact hd j k ne
  · apply le_trans (le_of_eq (Finset.sum_congr rfl ?_)) hk
    intro j _
    dsimp only [r]
    split
    · rename_i h
      simp only [penalty, h, zero_mul]
    · rfl
  · intro j
    dsimp only [r]
    split
    · have e := Nat.mul_le_mul_right B (show j.val + 1 + 1 ≤ B by omega)
      rw [Nat.add_mul, one_mul] at e
      have := (hi j).1
      change start j + _ ≤ B * B
      unfold start
      omega
    · rename_i h
      exact (finish j h).trans (Nat.le_mul_of_pos_left _ (by omega))

/-! ### A polynomial bound for the certificate -/

private theorem list_space {A : Type} [BitstringEncoding A] (l : List A) (m n : ℕ)
    (hl : l.length ≤ n) (ha : ∀ a ∈ l, (bitEncode a).length ≤ m) :
    (bitEncode l).length ≤ n * (2 * m + 1) := by
  apply le_trans _ (Nat.mul_le_mul_right (2 * m + 1) hl)
  clear hl
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    have h := ha a List.mem_cons_self
    have e := ih (fun b hb => ha b (List.mem_cons_of_mem _ hb))
    change (delimit (bitEncode a) ++ bitEncode l).length ≤ _
    rw [List.length_append, length_delimit, List.length_cons, Nat.add_mul l.length 1, one_mul]
    omega

private theorem pair_space {A B : Type} [BitstringEncoding A] [BitstringEncoding B] (p : A × B) :
    (bitEncode p).length = 2 * (bitEncode p.1).length + 1 + (bitEncode p.2).length := by
  change (delimit (bitEncode p.1) ++ bitEncode p.2).length = _
  rw [List.length_append, length_delimit]

private theorem row_space (a : Row) (m : ℕ) (hc : a.1.1.size ≤ m) (hk : a.1.2.size ≤ m)
    (hm : a.2.1.1.size ≤ m) (hs : a.2.1.2.1.size ≤ m) (he : a.2.1.2.2.size ≤ m)
    (ht : a.2.2.1.1.size ≤ m) (hw : a.2.2.1.2.size ≤ m) (hl : a.2.2.2.length ≤ m)
    (hd : ∀ d ∈ a.2.2.2, d.1 ≤ a.2.2.1.1 ∧ d.2 ≤ a.2.2.1.2) :
    (bitEncode a).length ≤ 22 * m + 11 + m * (6 * m + 3) := by
  have h := list_space a.2.2.2 (3 * m + 1) m hl fun d h => by
    have h₁ := (Nat.size_le_size (hd d h).1).trans ht
    have h₂ := (Nat.size_le_size (hd d h).2).trans hw
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    omega
  rw [show 2 * (3 * m + 1) + 1 = 6 * m + 3 by omega] at h
  simp only [pair_space, BinaryNatEncoding.length_bitEncode]
  omega

private noncomputable def space : Polynomial ℕ :=
  let m := Polynomial.C 2 * (Polynomial.X + Polynomial.C 2) + 1
  Polynomial.X * (Polynomial.C 2 * (Polynomial.C 22 * m + Polynomial.C 11 +
    m * (Polynomial.C 6 * m + Polynomial.C 3)) + 1)

private theorem complete {x : Bits} {i : Inst} (hx : bitDecode x = some i)
    (hw : WellFormed i) (h : TwoMachineUnitNoWaitJobShopWeightedTardinessFeasible i) :
    ∃ l, (bitEncode l).length ≤ space.eval x.length ∧ Accept i l := by
  obtain ⟨s, hs⟩ := extract hw h
  obtain ⟨r, ⟨hf, hd, hk⟩, hr⟩ := short_plan hx hs
  let t := fun j => (r j).2.2 - (i.1.get j).2.2.1
  choose tr hp hl hb using fun j => product_trace (i.1.get j).2.2.2 (t j)
  let d : Fin i.1.length → Detail := fun j => (r j, (t j, penalty (i.1.get j) (r j)), tr j)
  let l := book (List.ofFn d)
  have hn : l.length = i.1.length := by simp [l, book_length]
  let a := fun j : Fin i.1.length => l[j.val]'(by omega)
  have ea (j) : (a j).2 = d j ∧ (a j).1.1 = i.1.length - j.val ∧ (a j).1.2 ≤ i.2 := by
    obtain ⟨e, f, g⟩ := book_ofFn d j
    exact ⟨e, f, g.trans hk⟩
  have cover (b) (eb : b ∈ l) : ∃ j, a j = b := by
    obtain ⟨⟨j, hj⟩, rfl⟩ := List.mem_iff_get.mp eb
    exact ⟨⟨j, by omega⟩, rfl⟩
  refine ⟨l, ?_, (List.forall₂_iff_get.mpr ⟨hn.symm, ?_⟩), ledger_book _, ?_⟩
  · obtain ⟨hnx, hK, _⟩ := input_bounds hx
    let m := 2 * (x.length + 2) + 1
    have sb : i.2.size ≤ m := (Nat.size_le.mpr hK).trans (by unfold m; omega)
    have sn : i.1.length.size ≤ m := Nat.size_le.mpr
      (lt_of_le_of_lt (show i.1.length ≤ m by unfold m; omega) Nat.lt_two_pow_self)
    simp only [space, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_one, Polynomial.eval_X]
    apply list_space l (22 * m + 11 + m * (6 * m + 3)) x.length (hn.le.trans hnx)
    intro b eb
    obtain ⟨j, rfl⟩ := cover b eb
    obtain ⟨e, f, g⟩ := ea j
    obtain ⟨hm, _, em, es⟩ := hf j
    have he : (r j).2.2.size ≤ m := by
      have u := hr j
      rw [← pow_add] at u
      exact (Nat.size_le_size u).trans (by rw [Nat.size_pow]; unfold m; omega)
    have ht := (Nat.size_le_size (Nat.sub_le (r j).2.2 (i.1.get j).2.2.1)).trans he
    have hc := (Finset.single_le_sum (f := fun j => penalty (i.1.get j) (r j))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans hk
    apply row_space _ _ ((Nat.size_le_size (f.le.trans (Nat.sub_le _ _))).trans sn)
      ((Nat.size_le_size g).trans sb)
    all_goals rw [e]; dsimp only [d]
    · rw [em]
      exact (Nat.size_le_size (show (i.1.get j).1 ≤ 2 by omega)).trans
        (by have : Nat.size 2 = 2 := rfl; unfold m; omega)
    · exact (Nat.size_le_size (show (r j).2.1 ≤ (r j).2.2 by omega)).trans he
    · exact he
    · exact ht
    · exact (Nat.size_le_size hc).trans sb
    · exact (hl j).trans ht
    · exact hb j
  · intro k h₁ h₂
    let j : Fin i.1.length := ⟨k, h₁⟩
    change Valid i.2 (i.1.get j) (a j)
    obtain ⟨e, f, g⟩ := ea j
    obtain ⟨hm, hn, em, es⟩ := hf j
    unfold Valid
    rw [e, f]
    refine ⟨hm, hn, by omega, not_lt.mpr g, em, es, ?_, hp j⟩
    dsimp only [d, t]
    omega
  · intro b eb c ec
    obtain ⟨j, rfl⟩ := cover b eb
    obtain ⟨k, rfl⟩ := cover c ec
    rw [(ea j).1, (ea k).1]
    by_cases h : j = k
    · exact .inl (by rw [h])
    · exact .inr (hd j k h)

/-- **TWO-MACHINE UNIT-TIME NO-WAIT JOB SHOP, TOTAL WEIGHTED TARDINESS, belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem twoMachineUnitNoWaitJobShopWeightedTardiness_mem_NP :
    twoMachineUnitNoWaitJobShopWeightedTardinessDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨V, hv, hV⟩ := verifier
  refine ⟨space, V, hv, fun x => ?_⟩
  cases hx : bitDecode (α := Inst) x with
  | none => simp [twoMachineUnitNoWaitJobShopWeightedTardinessDec, hx, hV]
  | some i =>
    simp only [twoMachineUnitNoWaitJobShopWeightedTardinessDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, h⟩
      obtain ⟨l, hl, ha⟩ := complete hx hw h
      exact ⟨bitEncode l, hl, (hV _ _).mpr ⟨i, l, hx, bitDecode_bitEncode _, ha⟩⟩
    · rintro ⟨w, _, h⟩
      obtain ⟨i', l, hi, _, ha⟩ := (hV x w).mp h
      cases Option.some.inj (hi.symm.trans hx)
      exact sound ha

end MetaMathlibExt.Complexity.NPComplete.TwoMachineUnitNoWaitJobShopWeightedTardiness

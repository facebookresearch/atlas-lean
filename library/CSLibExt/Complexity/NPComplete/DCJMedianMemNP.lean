/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DCJMedianDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Bioinformatics.Rearrangement.DCJDistance
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.SubsetSumVerify
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Tactic.Linarith

/-!
# DCJ MEDIAN belongs to NP

The certificate lists the median and the successive graphs after each move on three paths.
The DCJ distance formula gives short paths independently of the binary budget. A loop over
nonempty suffixes of a framed list serves three purposes: comparing adjacent graphs, detecting
duplicate input edges and enumerating the extremities by the lengths of the remaining suffixes
of the doubled gene list. The latter lets us check graph equality extensionally.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DCJMedian

open MetaMathlibExt BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Bits := List Bool
private abbrev Edges := List (ℕ × ℕ)
private abbrev Path := List Edges
private abbrev Cert := Edges × Path × Path × Path

/-! ### A bounded loop over suffixes

The state consists of an accumulating bit, a framed context and the remaining list. Each step
keeps the context, tests the current nonempty suffix and skips its first frame. -/

private def step (f : Bits → Bool) (s : Bits) : Bits :=
  let r := afterFrame s.tail
  (s.headD false && (r.isEmpty || f s.tail)) :: (delimit (firstFrame s.tail) ++ afterFrame r)

private def run (f : Bits → Bool) (x l : Bits) : Bool :=
  let s := true :: (delimit x ++ l)
  ((step f)^[(bitEncode s).length + 1] s).headD false

private theorem polyRun {f : Bits → Bool} {g : Bits → Bits} (hf : IsPolyTime f)
    (hg : IsPolyTime g) : IsPolyTime fun x => run f x (g x) := by
  have hid : IsPolyTime (id : Bits → Bits) := by
    have he : scan (fun (_ : Unit) b => ((), [b])) (fun _ => []) () = id := by
      funext x
      induction x with
      | nil => rfl
      | cons b x ih => simp [scan, ih]
    rw [← he]
    exact polyScan _ _ _
  have ht := polyTail
  have hr := ht.comp polyAfterFrame
  have hb := combine Bool.and (polyHead hid)
    (combine Bool.or (hr.comp polyIsEmpty) (ht.comp hf))
  have hs : IsPolyTime (step f) :=
    polyAppend (hb.comp isPolyTime_singleton)
      (polyPack (ht.comp polyFirstFrame) (hr.comp polyAfterFrame))
  have hi := IsPolyTime.iterate hs 6 (by
    intro s
    have := length_frames s.tail
    have := length_afterFrame_le (afterFrame s.tail)
    simp only [length_bitEncode_bits, step, List.length_cons, List.length_append, length_delimit,
      List.length_tail] at *
    omega)
  exact polyHead ((polyAppend (polyConst [true]) (polyPack hid hg)).comp hi)

variable {α β σ : Type} [BitstringEncoding α] [BitstringEncoding β]

private theorem splitList {l : Bits} {as : List α} (hl : bitDecode l = some as) :
    (l = [] ∧ as = []) ∨ ∃ p r a t, l = delimit p ++ r ∧ as = a :: t ∧
      bitDecode p = some a ∧ bitDecode r = some t := by
  by_cases h : l = []
  · subst l
    exact .inl ⟨rfl, (Option.some.inj hl).symm⟩
  right
  cases hu : undelimit l with
  | none => rw [decode_list_none_of_undelimit_none h hu] at hl; contradiction
  | some pr =>
    obtain ⟨p, r⟩ := pr
    obtain rfl := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu
    rw [decode_list_delimit] at hl
    obtain ⟨a, ha, ht⟩ := Option.bind_eq_some_iff.mp hl
    obtain ⟨t, hr, rfl⟩ := Option.map_eq_some_iff.mp ht
    exact ⟨p, r, a, t, rfl, rfl, ha, hr⟩

private def suffixes (P : α → List α → Prop) : List α → Prop
  | [] => True
  | a :: as => P a as ∧ suffixes P as

private theorem run_iff (f : Bits → Bool) (x : Bits) {l : Bits} {as : List α}
    (hl : bitDecode l = some as) (P : α → List α → Prop)
    (h : ∀ p r a t, bitDecode p = some a → bitDecode r = some t → t.length < as.length →
      (f (delimit x ++ (delimit p ++ r)) = true ↔ P a t)) :
    run f x l = true ↔ suffixes P as := by
  suffices loop : ∀ (k : ℕ) (b : Bool) (ys : List α) (u : Bits), bitDecode u = some ys →
      ys.length ≤ as.length → ys.length ≤ k →
      (((step f)^[k] (b :: (delimit x ++ u))).headD false = true ↔ b = true ∧ suffixes P ys) by
    have := decoded_list_length_le hl
    simpa only [run, true_and] using loop ((bitEncode (true :: (delimit x ++ l))).length + 1)
      true as l hl le_rfl (by rw [length_bitEncode_bits]; simp; omega)
  intro k
  induction k with
  | zero =>
    intro b ys u hu _ hk
    rcases splitList hu with ⟨rfl, rfl⟩ | ⟨_, _, _, _, _, rfl, _, _⟩
    · simp [suffixes]
    · simp at hk
  | succ k ih =>
    intro b ys u hu hy hk
    rw [Function.iterate_succ_apply]
    rcases splitList hu with ⟨rfl, rfl⟩ | ⟨p, r, a, t, rfl, rfl, hp, hr⟩
    · have he : step f (b :: (delimit x ++ [])) = b :: (delimit x ++ []) := by
        simp only [step, List.tail_cons, List.headD_cons, afterFrame_delimit, firstFrame_delimit,
          afterFrame_nil, List.isEmpty_nil, Bool.true_or, Bool.and_true]
      rw [he, Function.iterate_fixed he]
      simp [suffixes]
    · have hne : (delimit p ++ r).isEmpty = false := by cases p <;> rfl
      have he : step f (b :: (delimit x ++ (delimit p ++ r))) =
          (b && f (delimit x ++ (delimit p ++ r))) :: (delimit x ++ r) := by
        simp only [step, List.tail_cons, List.headD_cons, afterFrame_delimit, firstFrame_delimit,
          hne, Bool.false_or]
      simp only [List.length_cons] at hy hk
      rw [he, ih _ t r hr (by omega) (by omega), Bool.and_eq_true, h _ _ _ _ hp hr hy]
      simp [suffixes, and_assoc]

/-! ### Polynomial-time observations

`R x a` relates the current raw context to its mathematical interpretation. `Field` produces
some encoding (not necessarily the canonical one); `Check` decides a proposition. Both require
polynomial time on *all* strings, and correctness only in related contexts. -/

private def Field (R : Bits → σ → Prop) (v : σ → α) : Prop :=
  ∃ f : Bits → Bits, IsPolyTime f ∧ ∀ x a, R x a → bitDecode (f x) = some (v a)

private def Check (R : Bits → σ → Prop) (P : σ → Prop) : Prop :=
  ∃ f : Bits → Bool, IsPolyTime f ∧ ∀ x a, R x a → (f x = true ↔ P a)

variable {R : Bits → σ → Prop} {P Q : σ → Prop}

private theorem Check.and (h : Check R P) (k : Check R Q) : Check R fun a => P a ∧ Q a := by
  obtain ⟨f, hf, ef⟩ := h
  obtain ⟨g, hg, eg⟩ := k
  exact ⟨_, combine Bool.and hf hg, fun x a hx => by simp [ef x a hx, eg x a hx]⟩

private theorem Check.not (h : Check R P) : Check R fun a => ¬ P a := by
  obtain ⟨f, hf, ef⟩ := h
  exact ⟨_, polyNotB hf, fun x a hx => by simp [← ef x a hx]⟩

private theorem Check.congr (h : Check R P) (e : ∀ a, P a ↔ Q a) : Check R Q := by
  obtain ⟨f, hf, ef⟩ := h
  exact ⟨f, hf, fun x a hx => (ef x a hx).trans (e a)⟩

private theorem Check.or (h : Check R P) (k : Check R Q) : Check R fun a => P a ∨ Q a := by
  obtain ⟨f, hf, ef⟩ := h
  obtain ⟨g, hg, eg⟩ := k
  exact ⟨_, combine Bool.or hf hg, fun x a hx => by simp [ef x a hx, eg x a hx]⟩

private theorem Check.imp (h : Check R P) (k : Check R Q) : Check R fun a => P a → Q a :=
  (h.not.or k).congr fun _ => or_iff_not_imp_left.trans (by simp)

private theorem Check.iff (h : Check R P) (k : Check R Q) : Check R fun a => P a ↔ Q a :=
  ((h.imp k).and (k.imp h)).congr fun _ => iff_iff_implies_and_implies.symm

private theorem Field.fst {v : σ → α × β} (h : Field R v) : Field R fun a => (v a).1 := by
  obtain ⟨f, hf, ef⟩ := h
  exact ⟨_, hf.comp polyFirstFrame, fun x a hx => (decode_pair_fields (ef x a hx)).1⟩

private theorem Field.snd {v : σ → α × β} (h : Field R v) : Field R fun a => (v a).2 := by
  obtain ⟨f, hf, ef⟩ := h
  exact ⟨_, hf.comp polyAfterFrame, fun x a hx => (decode_pair_fields (ef x a hx)).2⟩

private theorem Field.eq {v w : σ → ℕ} (h : Field R v) (k : Field R w) :
    Check R fun a => v a = w a := by
  obtain ⟨f, hf, ef⟩ := h
  obtain ⟨g, hg, eg⟩ := k
  refine ⟨_, polyNatEq hf hg, fun x a hx => ?_⟩
  have ev : decodeNat (f x) = v a := Option.some.inj (ef x a hx)
  have ew : decodeNat (g x) = w a := Option.some.inj (eg x a hx)
  simp [ev, ew]

private theorem Field.truth {v : σ → Bool} (h : Field R v) : Check R fun a => v a = true := by
  obtain ⟨f, hf, ef⟩ := h
  exact ⟨_, polyHead hf, fun x a hx => by simp [bool_eq_of_decode (ef x a hx)]⟩

private theorem Field.cons {v : σ → α} {w : σ → List α} (h : Field R v) (k : Field R w) :
    Field R fun a => v a :: w a := by
  obtain ⟨f, hf, ef⟩ := h
  obtain ⟨g, hg, eg⟩ := k
  exact ⟨_, polyPack hf hg, fun x a hx => by simp [decode_list_delimit, ef x a hx, eg x a hx]⟩

private theorem Field.append {v w : σ → List α} (h : Field R v) (k : Field R w) :
    Field R fun a => v a ++ w a := by
  obtain ⟨f, hf, ef⟩ := h
  obtain ⟨g, hg, eg⟩ := k
  refine ⟨_, polyAppend hf hg, fun x a hx => ?_⟩
  dsimp only
  have hu := ef x a hx
  generalize f x = u, v a = l at hu ⊢
  induction l generalizing u with
  | nil =>
    rcases splitList hu with ⟨rfl, -⟩ | ⟨_, _, _, _, _, he, _, _⟩
    · simpa using eg x a hx
    · contradiction
  | cons y l ih =>
    rcases splitList hu with ⟨_, he⟩ | ⟨p, r, z, t, rfl, he, hp, hr⟩
    · contradiction
    cases he
    simp [List.append_assoc, decode_list_delimit, hp, ih r hr]

private theorem Field.nil {v : σ → List α} (h : Field R v) : Check R fun a => v a = [] := by
  obtain ⟨f, hf, ef⟩ := h
  refine ⟨_, hf.comp polyIsEmpty, fun x a hx => ?_⟩
  rcases splitList (ef x a hx) with ⟨e, e'⟩ | ⟨p, r, y, t, e, e', _, _⟩
  · simp [e, e']
  · cases p <;> simp [e, e', delimit]

private theorem Field.head {v : σ → List (List α)} (h : Field R v) :
    Field R fun a => (v a).headD [] := by
  obtain ⟨f, hf, ef⟩ := h
  refine ⟨_, hf.comp polyFirstFrame, fun x a hx => ?_⟩
  rcases splitList (ef x a hx) with ⟨e, e'⟩ | ⟨p, r, y, t, e, e', hp, _⟩
  · dsimp only; rw [e', Function.comp_apply, e]; rfl
  · simpa [e, e'] using hp

private theorem Field.below {v : σ → ℕ} {w : σ → List α} (h : Field R v) (k : Field R w) :
    Check R fun a => v a < (w a).length := by
  obtain ⟨f, hf, ef⟩ := h
  obtain ⟨g, hg, eg⟩ := k
  refine ⟨_, polyFrameLt hf hg, fun x a hx => ?_⟩
  have ev : decodeNat (f x) = v a := Option.some.inj (ef x a hx)
  simp [frameLt_decode (eg x a hx), ev]

/-! ### Two interpretations of the loop variable -/

private def AtSuffix (R : Bits → σ → Prop) (α : Type) [BitstringEncoding α]
    (x : Bits) (a : σ × α × List α) : Prop :=
  R (firstFrame x) a.1 ∧ bitDecode (firstFrame (afterFrame x)) = some a.2.1 ∧
    bitDecode (afterFrame (afterFrame x)) = some a.2.2

private theorem Field.outer {v : σ → β} (h : Field R v) (α : Type) [BitstringEncoding α] :
    Field (AtSuffix R α) fun a => v a.1 := by
  obtain ⟨f, hf, ef⟩ := h
  exact ⟨_, polyFirstFrame.comp hf, fun _ _ hx => ef _ _ hx.1⟩

private theorem here : Field (AtSuffix R α) fun a => a.2.1 :=
  ⟨_, polyAfterFrame.comp polyFirstFrame, fun _ _ hx => hx.2.1⟩

private theorem rest : Field (AtSuffix R α) fun a => a.2.2 :=
  ⟨_, polyAfterFrame.comp polyAfterFrame, fun _ _ hx => hx.2.2⟩

private theorem Field.visit {v : σ → List α} (h : Field R v) {F : σ → α → List α → Prop}
    (k : Check (AtSuffix R α) fun a => F a.1 a.2.1 a.2.2) :
    Check R fun a => suffixes (F a) (v a) := by
  obtain ⟨g, hg, eg⟩ := h
  obtain ⟨f, hf, ef⟩ := k
  refine ⟨_, polyRun hf hg, fun x a hx => run_iff f x (eg x a hx) (F a) ?_⟩
  intro p r y t hp hr _
  exact ef _ (a, y, t) (by simp only [AtSuffix, firstFrame_delimit, afterFrame_delimit];
                            exact ⟨hx, hp, hr⟩)

private theorem Field.all {v : σ → List α} (h : Field R v) {F : σ → α → Prop}
    (k : Check (AtSuffix R α) fun a => F a.1 a.2.1) :
    Check R fun a => ∀ y ∈ v a, F a y := by
  apply (h.visit (F := fun a y _ => F a y) k).congr
  intro a
  induction v a with
  | nil => simp [suffixes]
  | cons y t ih => simp [suffixes, ih]

private theorem Field.mem {v : σ → Edges} {a b : σ → ℕ} (h : Field R v)
    (ha : Field R a) (hb : Field R b) : Check R fun s => (a s, b s) ∈ v s := by
  have e := here (R := R) (α := ℕ × ℕ)
  have k := ((ha.outer _).eq e.fst).and ((hb.outer _).eq e.snd)
  apply (h.all (F := fun s y => ¬ (a s = y.1 ∧ b s = y.2)) k.not).not.congr
  intro s
  simp

private theorem Field.nodup {v : σ → Edges} (h : Field R v) : Check R fun a => (v a).Nodup := by
  have e := here (R := R) (α := ℕ × ℕ)
  apply (h.visit (F := fun _ y t => (y.1, y.2) ∉ t) (rest.mem e.fst e.snd).not).congr
  intro a
  induction v a with
  | nil => simp [suffixes]
  | cons y t ih => simp [suffixes, ih]

/-- A number represented by the frame count of a Boolean list. -/
private def Unary (R : Bits → σ → Prop) (n : σ → ℕ) : Prop :=
  ∃ v : σ → Bits, Field R v ∧ ∀ a, (v a).length = n a

variable {n : σ → ℕ}

private def AtVertex (R : Bits → σ → Prop) (n : σ → ℕ) (x : Bits)
    (a : Σ s, Fin (n s)) : Prop :=
  R (firstFrame x) a.1 ∧ ∃ t : Bits, bitDecode (afterFrame (afterFrame x)) = some t ∧
    t.length = a.2.val

private theorem Field.liftV {v : σ → α} (h : Field R v) (n : σ → ℕ) :
    Field (AtVertex R n) fun a => v a.1 := by
  obtain ⟨f, hf, ef⟩ := h
  exact ⟨_, polyFirstFrame.comp hf, fun _ _ hx => ef _ _ hx.1⟩

private theorem Unary.liftV {m : σ → ℕ} (h : Unary R m) (n : σ → ℕ) :
    Unary (AtVertex R n) fun a => m a.1 := by
  obtain ⟨v, hv, e⟩ := h
  exact ⟨_, hv.liftV n, fun a => e a.1⟩

private theorem Unary.outer (h : Unary R n) (α : Type) [BitstringEncoding α] :
    Unary (AtSuffix R α) fun a => n a.1 := by
  obtain ⟨v, hv, e⟩ := h
  exact ⟨_, hv.outer α, fun a => e a.1⟩

private theorem Unary.all (hn : Unary R n) {F : ∀ a, Fin (n a) → Prop}
    (h : Check (AtVertex R n) fun a => F a.1 a.2) : Check R fun a => ∀ i, F a i := by
  obtain ⟨v, ⟨g, hg, eg⟩, e⟩ := hn
  obtain ⟨f, hf, ef⟩ := h
  refine ⟨_, polyRun hf hg, fun x a hx => ?_⟩
  let P : Bool → Bits → Prop := fun _ t => ∀ h : t.length < n a, F a ⟨t.length, h⟩
  have aux (l : Bits) : suffixes P l ↔ ∀ i : Fin (n a), i.val < l.length → F a i := by
    induction l with
    | nil => simp [suffixes]
    | cons y t ih =>
      rw [suffixes, ih, List.length_cons]
      constructor
      · rintro ⟨ht, hl⟩ ⟨i, hi⟩ hlt
        change i < t.length + 1 at hlt
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with h' | rfl
        · exact hl _ h'
        · exact ht hi
      · exact fun k => ⟨fun hi => k ⟨_, hi⟩ (Nat.lt_succ_self _),
          fun i hi => k i (Nat.lt_succ_of_lt hi)⟩
  rw [run_iff f x (eg x a hx) P, aux, e]
  · exact ⟨fun k i => k i i.isLt, fun k i _ => k i⟩
  · intro p r y t _ hr ht
    rw [e] at ht
    have hh := ef (delimit x ++ (delimit p ++ r)) ⟨a, ⟨t.length, ht⟩⟩ (by
      simp only [AtVertex, firstFrame_delimit, afterFrame_delimit]
      exact ⟨hx, t, hr, rfl⟩)
    exact hh.trans ⟨fun k _ => k, fun k => k ht⟩

private theorem Unary.ex (hn : Unary R n) {F : ∀ a, Fin (n a) → Prop}
    (h : Check (AtVertex R n) fun a => F a.1 a.2) : Check R fun a => ∃ i, F a i :=
  (hn.all (F := fun a i => ¬ F a i) h.not).not.congr fun _ => by simp

private def Vertex (R : Bits → σ → Prop) {n : σ → ℕ} (u : ∀ a, Fin (n a)) : Prop :=
  ∃ f : Bits → Bits, IsPolyTime f ∧ ∀ x a, R x a →
    ∃ t : Bits, bitDecode (f x) = some t ∧ t.length = (u a).val

private theorem lastV (R : Bits → σ → Prop) (n : σ → ℕ) :
    Vertex (AtVertex R n) (n := fun a => n a.1) (fun a => a.2) :=
  ⟨_, polyAfterFrame.comp polyAfterFrame, fun _ _ hx => hx.2⟩

variable {u v w z : ∀ a, Fin (n a)}

private theorem Vertex.up (h : Vertex R u) :
    Vertex (AtVertex R n) (n := fun a => n a.1) (fun a => u a.1) := by
  obtain ⟨f, hf, ef⟩ := h
  exact ⟨_, polyFirstFrame.comp hf, fun _ _ hx => ef _ _ hx.1⟩

private theorem Vertex.eq (hu : Vertex R u) (hv : Vertex R v) :
    Check R fun a => u a = v a := by
  obtain ⟨f, hf, ef⟩ := hu
  obtain ⟨g, hg, eg⟩ := hv
  have ht : IsPolyTime (fun _ : Bits => true) := polyHead (polyConst [true])
  refine ⟨_, polyAll2 (P := fun _ _ _ => true) ht (polyConst []) hf hg, fun x a hx => ?_⟩
  obtain ⟨l, hl, el⟩ := ef x a hx
  obtain ⟨r, hr, er⟩ := eg x a hx
  rw [all2_decode (Q := fun _ _ => true) hl hr (by intros; rfl)]
  simp [el, er, Fin.ext_iff]

private theorem Vertex.pairEq (hu : Vertex R u) (hv : Vertex R v) (hw : Vertex R w)
    (hz : Vertex R z) : Check R fun a => s(u a, v a) = s(w a, z a) :=
  (((hu.eq hw).and (hv.eq hz)).or ((hu.eq hz).and (hv.eq hw))).congr fun _ =>
    Sym2.eq_iff.symm

private theorem Vertex.matches (hu : Vertex R u) {b : σ → ℕ} (hb : Field R b) :
    Check R fun a => (u a).val = b a := by
  obtain ⟨f, hf, ef⟩ := hu
  obtain ⟨g, hg, eg⟩ := hb
  refine ⟨_, polyFrameCountEq hg hf, fun x a hx => ?_⟩
  obtain ⟨t, ht, et⟩ := ef x a hx
  have eb : decodeNat (g x) = b a := Option.some.inj (eg x a hx)
  simp [frameCountEq_decode ht, et, eb]

private theorem Vertex.outer (hu : Vertex R u) :
    Vertex (AtSuffix R (ℕ × ℕ)) (n := fun a => n a.1) (fun a => u a.1) := by
  obtain ⟨f, hf, ef⟩ := hu
  exact ⟨_, polyFirstFrame.comp hf, fun _ _ hx => ef _ _ hx.1⟩

private theorem Field.hasPair {e : σ → Edges} (he : Field R e) (hu : Vertex R u)
    (hv : Vertex R v) : Check R fun a => ((u a).val, (v a).val) ∈ e a := by
  have k := here (R := R) (α := ℕ × ℕ)
  have h := (hu.outer.matches k.fst).and (hv.outer.matches k.snd)
  apply (he.all (F := fun a y => ¬ ((u a).val = y.1 ∧ (v a).val = y.2)) h.not).not.congr
  intro a
  simp

/-! ### Graph expressions

A graph is observable if adjacency can be tested after binding two more vertices. This remains
true after taking unions, adding single edges or deleting edges. -/

private abbrev Graph (n : σ → ℕ) := ∀ a, SimpleGraph (Fin (n a))

private def Observable (R : Bits → σ → Prop) {n : σ → ℕ} (G : Graph n) : Prop :=
  Check (AtVertex (AtVertex R n) (fun a => n a.1)) fun a => (G a.1.1).Adj a.1.2 a.2

variable {G H : Graph n}

private theorem Unary.up (h : Unary R n) : Unary (AtVertex R n) (fun a => n a.1) := h.liftV n

private theorem Observable.eq (hn : Unary R n) (hG : Observable R G) (hH : Observable R H) :
    Check R fun a => G a = H a := by
  apply (hn.all (F := fun a x => ∀ y, (G a).Adj x y ↔ (H a).Adj x y)
    (hn.up.all (F := fun a y => (G a.1).Adj a.2 y ↔ (H a.1).Adj a.2 y)
      (Check.iff hG hH))).congr
  exact fun a => ⟨fun h => SimpleGraph.ext (funext fun x => funext fun y => propext (h x y)),
    fun h => by rw [h]; simp⟩

private theorem Observable.union (hG : Observable R G) (hH : Observable R H) :
    Observable R (n := n) (fun a => G a ⊔ H a) := Check.or hG hH

private theorem observable_edge (hu : Vertex R u) (hv : Vertex R v) :
    Observable R (n := n) (fun a => SimpleGraph.edge (u a) (v a)) := by
  have x := (lastV R n).up
  have y := lastV (AtVertex R n) (fun a => n a.1)
  exact ((((x.eq hu.up.up).and (y.eq hv.up.up)).or
    ((x.eq hv.up.up).and (y.eq hu.up.up))).and (x.eq y).not).congr fun _ =>
      (SimpleGraph.edge_adj _ _ _ _).symm

private theorem Observable.cut (hG : Observable R G) (hu : Vertex R u) (hv : Vertex R v) :
    Observable R (n := n) (fun a => (G a).deleteEdges {s(u a, v a)}) := by
  have x := (lastV R n).up
  have y := lastV (AtVertex R n) (fun a => n a.1)
  exact (Check.and hG (x.pairEq y hu.up.up hv.up.up).not).congr fun _ =>
    by simp [SimpleGraph.deleteEdges_adj]

private theorem Observable.cut₂ (hG : Observable R G) (hu : Vertex R u) (hv : Vertex R v)
    (hw : Vertex R w) (hz : Vertex R z) :
    Observable R (n := n) (fun a => (G a).deleteEdges {s(u a, v a), s(w a, z a)}) := by
  have x := (lastV R n).up
  have y := lastV (AtVertex R n) (fun a => n a.1)
  exact (Check.and hG ((x.pairEq y hu.up.up hv.up.up).or
    (x.pairEq y hw.up.up hz.up.up)).not).congr fun _ => by simp [SimpleGraph.deleteEdges_adj]

open Cslib.Complexity.Karp (edgeGraph)

variable {e d : σ → Edges}

private theorem Field.adj (he : Field R e) (hu : Vertex R u) (hv : Vertex R v) :
    Check R fun a => (edgeGraph (n a) (e a)).Adj (u a) (v a) :=
  (hu.eq hv).not.and ((he.hasPair hu hv).or (he.hasPair hv hu))

private theorem Field.graph (he : Field R e) (n : σ → ℕ) :
    Observable R (n := n) (fun a => edgeGraph (n a) (e a)) :=
  ((he.liftV n).liftV _).adj (lastV R n).up (lastV _ _)

private theorem Field.telomere (he : Field R e) (hn : Unary R n) (hu : Vertex R u) :
    Check R fun a => ∀ y, ¬ (edgeGraph (n a) (e a)).Adj (u a) y := by
  apply hn.all
  exact ((he.liftV n).adj hu.up (lastV _ _)).not

private theorem Field.isGenome (he : Field R e) (hn : Unary R n) :
    Check R fun a => IsGenome (edgeGraph (n a) (e a)) := by
  unfold IsGenome
  apply hn.all
  apply hn.up.all
  apply hn.up.up.all
  have p := (lastV R n).up.up
  have q := (lastV (AtVertex R n) (fun a => n a.1)).up
  have r := lastV (AtVertex (AtVertex R n) (fun a => n a.1)) (fun a => n a.1.1)
  have E := ((he.liftV n).liftV (fun a => n a.1)).liftV (fun a => n a.1.1)
  exact (E.adj p q).imp ((E.adj p r).imp (q.eq r))

private theorem Field.dcj (he : Field R e) (hd : Field R d) (hn : Unary R n) :
    Check R fun a => IsDCJ (edgeGraph (n a) (e a)) (edgeGraph (n a) (d a)) := by
  have p := (lastV R n).up
  have q := lastV (AtVertex R n) (fun a => n a.1)
  have E := (he.liftV n).liftV (fun a => n a.1)
  have D := (hd.liftV n).liftV (fun a => n a.1)
  have G := E.graph (fun a => n a.1.1)
  have H := D.graph (fun a => n a.1.1)
  unfold IsDCJ
  refine Check.or ?_ (Check.or ?_ (Check.or ?_ ?_))
  · apply hn.ex
    apply hn.up.ex
    exact (E.adj p q).and (Observable.eq hn.up.up H (G.cut p q))
  · apply hn.ex
    apply hn.up.ex
    exact (p.eq q).not.and ((E.telomere hn.up.up p).and ((E.telomere hn.up.up q).and
      (Observable.eq hn.up.up H (G.union (observable_edge p q)))))
  · apply hn.ex
    apply hn.up.ex
    apply hn.up.up.ex
    have r := lastV (AtVertex (AtVertex R n) (fun a => n a.1)) (fun a => n a.1.1)
    have E' := E.liftV (fun a => n a.1.1)
    have D' := D.liftV (fun a => n a.1.1)
    exact (E'.adj p.up q.up).and ((E'.telomere hn.up.up.up r).and
      (Observable.eq hn.up.up.up (D'.graph _)
        (((E'.graph _).cut p.up q.up).union (observable_edge p.up r))))
  · apply hn.ex
    apply hn.up.ex
    apply hn.up.up.ex
    apply hn.up.up.up.ex
    have r := (lastV (AtVertex (AtVertex R n) (fun a => n a.1)) (fun a => n a.1.1)).up
    have s := lastV (AtVertex (AtVertex (AtVertex R n) (fun a => n a.1)) (fun a => n a.1.1))
      (fun a => n a.1.1.1)
    have E' := (E.liftV (fun a => n a.1.1)).liftV (fun a => n a.1.1.1)
    have D' := (D.liftV (fun a => n a.1.1)).liftV (fun a => n a.1.1.1)
    exact (E'.adj p.up.up q.up.up).and ((E'.adj r s).and
      ((p.up.up.pairEq q.up.up r s).not.and (Observable.eq hn.up.up.up.up (D'.graph _)
        ((((E'.graph _).cut₂ p.up.up q.up.up r s).union (observable_edge p.up.up r)).union
          (observable_edge q.up.up s)))))

/-! ### The certificate predicate -/

private def route (i : DCJMedianInstance) (e m : Edges) (p : Path) : Prop :=
  let l := (e :: p).map (genome i)
  l.IsChain IsDCJ ∧ l.getLast? = some (genome i m)

private def valid (i : DCJMedianInstance) (c : Cert) : Prop :=
  WellFormed i ∧ IsGenome (genome i c.1) ∧
  c.2.1.length + c.2.2.1.length + c.2.2.2.length ≤ i.2.2.2.2 ∧
  route i i.2.1 c.1 c.2.1 ∧ route i i.2.2.1 c.1 c.2.2.1 ∧ route i i.2.2.2.1 c.1 c.2.2.2

private theorem route_iff (i : DCJMedianInstance) (e m : Edges) (p : Path) :
    suffixes (fun y t => (t = [] → genome i y = genome i m) ∧
      (t ≠ [] → IsDCJ (genome i y) (genome i (t.headD [])))) (e :: p) ↔ route i e m p := by
  induction p generalizing e with
  | nil => simp [suffixes, route]
  | cons y t ih =>
    rw [suffixes, ih]
    simp [route, List.isChain_cons_cons, and_assoc]

variable {i : σ → DCJMedianInstance}

private theorem Field.extremities (hi : Field R i) : Unary R fun a => 2 * numGenes (i a) :=
  ⟨_, hi.fst.append hi.fst, fun _ => by simp [numGenes, two_mul]⟩

private theorem Field.genomeList (hi : Field R i) (he : Field R e) :
    Check R fun a => GenomeList (i a) (e a) := by
  have hn := (hi.fst.append hi.fst).outer (ℕ × ℕ)
  have y := here (R := R) (α := ℕ × ℕ)
  unfold GenomeList
  refine he.nodup.and (Check.and ?_ (he.isGenome hi.extremities))
  apply he.all
  have h := (y.fst.below hn).and ((y.snd.below hn).and
    ((y.fst.eq y.snd).not.and ((he.outer _).mem y.snd y.fst).not))
  exact h.congr fun _ => by simp [numGenes, two_mul]

private theorem Field.wellFormed (hi : Field R i) : Check R fun a => WellFormed (i a) := by
  unfold WellFormed
  refine Check.and ?_ ((hi.genomeList hi.snd.fst).and ((hi.genomeList hi.snd.snd.fst).and
    (hi.genomeList hi.snd.snd.snd.fst)))
  apply hi.fst.all
  exact here.truth

private theorem checkRoute {p : σ → Path} (hi : Field R i) (he : Field R e)
    (hm : Field R d) (hp : Field R p) : Check R fun a => route (i a) (e a) (d a) (p a) := by
  have hn := hi.extremities.outer Edges
  have y := here (R := R) (α := Edges)
  have t := rest (R := R) (α := Edges)
  have h := (t.nil.imp (Observable.eq hn (y.graph _) ((hm.outer _).graph _))).and
    (t.nil.not.imp (y.dcj t.head hn))
  exact ((he.cons hp).visit (F := fun a z l => (l = [] → genome (i a) z = genome (i a) (d a)) ∧
    (l ≠ [] → IsDCJ (genome (i a) z) (genome (i a) (l.headD [])))) h).congr
      fun a => route_iff _ _ _ _

/-! ### Summing the lengths against a binary budget

Accumulate one binary increment per frame. No loop runs for a number of iterations set by
an untrusted binary value. -/

open Cslib.Complexity.Karp.SSVerify (incB incB_encodeNat length_incB)

private def addStep (s : Bits) : Bits :=
  delimit (incB (!(afterFrame s).isEmpty) (firstFrame s)) ++ afterFrame (afterFrame s)

private theorem polyAddStep : IsPolyTime addStep := by
  let transition (c b : Bool) := (b && c, [b ^^ c])
  let finish (c : Bool) := if c then [true] else []
  have poly (c : Bool) : IsPolyTime (incB c) := by
    have e : scan transition finish c = incB c := by
      funext l
      induction l generalizing c with
      | nil => rfl
      | cons b l ih => simp [scan, transition, incB, ih]
    rw [← e]
    exact polyScan _ _ _
  have h := polyIte (polyAfterFrame.comp polyIsEmpty) (polyFirstFrame.comp (poly false))
    (polyFirstFrame.comp (poly true))
  convert polyPack h (polyAfterFrame.comp polyAfterFrame) using 2 with s
  simp only [addStep, Function.comp_apply]
  cases (afterFrame s).isEmpty <;> rfl

private theorem addStep_iterate (k m : ℕ) {l : Bits} {as : List α} (hl : bitDecode l = some as)
    (hk : as.length ≤ k) :
    addStep^[k] (delimit (encodeNat m) ++ l) = delimit (encodeNat (m + as.length)) ++ [] := by
  induction k generalizing m as l with
  | zero =>
    rcases splitList hl with ⟨rfl, rfl⟩ | ⟨_, _, _, _, _, rfl, _, _⟩
    · rfl
    · simp at hk
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    rcases splitList hl with ⟨rfl, rfl⟩ | ⟨p, r, a, t, rfl, rfl, _, hr⟩
    · have e : addStep (delimit (encodeNat m) ++ []) = delimit (encodeNat m) ++ [] := by
        simp only [addStep, firstFrame_delimit, afterFrame_delimit, afterFrame_nil,
          List.isEmpty_nil, Bool.not_true, incB_encodeNat, Bool.toNat_false, Nat.add_zero]
      rw [e, Function.iterate_fixed e]
      rfl
    · have hne : (delimit p ++ r).isEmpty = false := by cases p <;> rfl
      simp only [addStep, firstFrame_delimit, afterFrame_delimit, hne, Bool.not_false,
        incB_encodeNat, Bool.toNat_true, List.length_cons] at hk ⊢
      rw [ih (m + 1) hr (by omega), show m + 1 + t.length = m + (t.length + 1) by omega]

private theorem Field.binaryLength {v : σ → List α} (h : Field R v) :
    Field R fun a => (v a).length := by
  obtain ⟨f, hf, ef⟩ := h
  have hs := IsPolyTime.iterate polyAddStep 9 (fun s => by
    have := length_incB (!(afterFrame s).isEmpty) (firstFrame s)
    have := length_frames s
    have := length_afterFrame_le (afterFrame s)
    rw [length_bitEncode_bits, length_bitEncode_bits]
    simp only [addStep, List.length_append, length_delimit]
    omega)
  refine ⟨_, ((polyPack (polyConst (encodeNat 0)) hf).comp hs).comp polyFirstFrame,
    fun x a hx => ?_⟩
  simp only [Function.comp_apply]
  rw [addStep_iterate _ 0 (ef x a hx) (by
    have := decoded_list_length_le (ef x a hx)
    rw [length_bitEncode_bits]; simp; omega), firstFrame_delimit, Nat.zero_add]
  exact congrArg some (decode_encodeNat _)

private theorem Field.le {v w : σ → ℕ} (h : Field R v) (k : Field R w) :
    Check R fun a => v a ≤ w a := by
  obtain ⟨f, hf, ef⟩ := h
  obtain ⟨g, hg, eg⟩ := k
  refine ⟨_, polyNotB (polyNatLt hg hf), fun x a hx => ?_⟩
  have ev : decodeNat (f x) = v a := Option.some.inj (ef x a hx)
  have ew : decodeNat (g x) = w a := Option.some.inj (eg x a hx)
  simp [ev, ew]

private theorem checkValid {c : σ → Cert} (hi : Field R i) (hc : Field R c) :
    Check R fun a => valid (i a) (c a) := by
  have p := hc.snd.fst
  have q := hc.snd.snd.fst
  have r := hc.snd.snd.snd
  have budget := ((p.append q).append r).binaryLength.le hi.snd.snd.snd.snd
  exact hi.wellFormed.and ((hc.fst.isGenome hi.extremities).and
    ((budget.congr (Q := fun a => (c a).2.1.length + (c a).2.2.1.length + (c a).2.2.2.length ≤
      (i a).2.2.2.2) fun _ => by simp [add_assoc]).and ((checkRoute hi hi.snd.fst hc.fst p).and
        ((checkRoute hi hi.snd.snd.fst hc.fst q).and (checkRoute hi hi.snd.snd.snd.fst hc.fst r)))))

open Classical in
private noncomputable def verify (q : Bits × Bits) : Bool :=
  match bitDecode q.1, bitDecode q.2 with
  | some i, some c => decide (valid i c)
  | _, _ => false

private theorem polyVerify : IsPolyTime verify := by
  let X := unframeBits ∘ firstFrame
  let W := unframeBits ∘ afterFrame
  let R : Bits → DCJMedianInstance × Cert → Prop := fun s a =>
    bitDecode (X s) = some a.1 ∧ bitDecode (W s) = some a.2
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx : IsPolyTime X := polyFirstFrame.comp hu
  have hw : IsPolyTime W := polyAfterFrame.comp hu
  have hi : Field R Prod.fst := ⟨X, hx, fun _ _ h => h.1⟩
  have hc : Field R Prod.snd := ⟨W, hw, fun _ _ h => h.2⟩
  obtain ⟨f, hf, ef⟩ := checkValid hi hc
  have edges : PolyDecodable Edges := polyDecodable_list
    (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have path := polyDecodable_list edges
  have inst : PolyDecodable DCJMedianInstance := polyDecodable_prod
    (polyDecodable_list polyDecodable_bool) (polyDecodable_prod edges
      (polyDecodable_prod edges (polyDecodable_prod edges polyDecodable_nat)))
  have cert : PolyDecodable Cert := polyDecodable_prod edges
    (polyDecodable_prod path (polyDecodable_prod path path))
  refine polyFromRaw (combine Bool.and (combine Bool.and (inst _ hx) (cert _ hw)) hf) ?_
  rintro ⟨x, w⟩
  have ex : X (bitEncode (x, w)) = x := by
    change unframeBits (firstFrame (delimit (bitEncode x) ++ bitEncode w)) = x
    rw [firstFrame_delimit, unframeBits_encode]
  have ew : W (bitEncode (x, w)) = w := by
    change unframeBits (afterFrame (delimit (bitEncode x) ++ bitEncode w)) = w
    rw [afterFrame_delimit, unframeBits_encode]
  rw [Bool.eq_iff_iff]
  cases ei : bitDecode (α := DCJMedianInstance) x with
  | none => simp [ex, ei, verify]
  | some i =>
    cases ec : bitDecode (α := Cert) w with
    | none => simp [ew, ec, verify]
    | some c =>
      have er : R (bitEncode (x, w)) (i, c) := ⟨ex.symm ▸ ei, ew.symm ▸ ec⟩
      simp [ex, ew, ei, ec, verify, ef _ _ er]

/-! ### Soundness and small certificates -/

private theorem within_of_route {i : DCJMedianInstance} {e m : Edges} {p : Path}
    (h : route i e m p) : DCJWithin (genome i e) (genome i m) p.length :=
  ⟨(e :: p).map (genome i), by simp, rfl, h.2, h.1⟩

private theorem sound {i : DCJMedianInstance} {c : Cert} (h : valid i c) :
    WellFormed i ∧ DCJMedianFeasible i := by
  obtain ⟨hw, hm, hk, ha, hb, hc⟩ := h
  exact ⟨hw, _, hm, _, _, _, hk, within_of_route ha, within_of_route hb, within_of_route hc⟩

/-- The distance formula gives an even stronger cap than cutting and rejoining all edges:
a shortest route takes at most the number of genes. -/
private theorem short_path {N k : ℕ} {G H : SimpleGraph (Fin (2 * N))}
    (hg : IsGenome G) (hh : IsGenome H) (hk : DCJWithin G H k) :
    ∃ p : List (SimpleGraph (Fin (2 * N))), p.length ≤ N ∧ p.length ≤ k ∧
      (G :: p).IsChain IsDCJ ∧ (G :: p).getLast? = some H := by
  obtain ⟨d, hd, ⟨l, hl, h₀, h₁, hc⟩, hmin⟩ :=
    WantedExt.Biology.ComputationalBiology.DCJDistanceWanted.dcj_distance G H hg hh
  have := hmin k hk
  cases l with
  | nil => contradiction
  | cons a l =>
    obtain rfl : a = G := Option.some.inj h₀
    rw [List.length_cons] at hl
    exact ⟨l, by omega, by omega, hc, h₁⟩

private def graphBound (n : ℕ) := 2 * n * (2 * n) * (6 * (2 * n) + 3)

/-- List all ordered adjacent pairs. This works even without a matching invariant for the
intermediate graphs, and the length estimate only needs the size of the vertex set. -/
private theorem represent (i : DCJMedianInstance) (G : SimpleGraph (Fin (2 * numGenes i))) :
    ∃ e : Edges, genome i e = G ∧ (bitEncode e).length ≤ graphBound (numGenes i) := by
  classical
  let N := 2 * numGenes i
  let l := (Finset.univ : Finset (Fin N × Fin N)).toList.filter fun p => G.Adj p.1 p.2
  let e := l.map fun p => (p.1.val, p.2.val)
  have mem (x y : Fin N) : (x.val, y.val) ∈ e ↔ G.Adj x y := by
    constructor
    · intro h
      obtain ⟨⟨a, b⟩, hab, he⟩ := List.mem_map.mp h
      obtain ⟨rfl, rfl⟩ : a = x ∧ b = y :=
        ⟨Fin.ext (Prod.mk.inj he).1, Fin.ext (Prod.mk.inj he).2⟩
      exact of_decide_eq_true (List.mem_filter.mp hab).2
    · intro h
      exact List.mem_map.mpr ⟨(x, y), by simp [l, h], rfl⟩
  refine ⟨e, ?_, ?_⟩
  · ext x y
    rw [genome, edgeGraph, SimpleGraph.fromRel_adj, mem, mem]
    exact ⟨fun h => h.2.elim id SimpleGraph.Adj.symm, fun h => ⟨h.ne, .inl h⟩⟩
  · have hlen : e.length ≤ N * N := by
      simp only [e, List.length_map]
      exact (List.length_filter_le _ _).trans (by simp)
    have he : ∀ p ∈ e, p.1 < N ∧ p.2 < N := by
      intro p hp
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
      exact ⟨q.1.isLt, q.2.isLt⟩
    exact (GraphColoring.Verification.witness_length_le e N he).trans
      (Nat.mul_le_mul_right _ hlen)

private theorem short_route {i : DCJMedianInstance} {e m : Edges} {k : ℕ}
    (he : IsGenome (genome i e)) (hm : IsGenome (genome i m))
    (hk : DCJWithin (genome i e) (genome i m) k) :
    ∃ p, route i e m p ∧ p.length ≤ k ∧
      (bitEncode p).length ≤ numGenes i * (2 * graphBound (numGenes i) + 1) := by
  obtain ⟨l, hl, hlk, hc, ht⟩ := short_path he hm hk
  choose enc henc hb using represent i
  have hmap : (l.map enc).map (genome i) = l := by
    simp [List.map_map, Function.comp_def, henc]
  refine ⟨l.map enc, by simpa [route, hmap] using And.intro hc ht, by simpa using hlk, ?_⟩
  apply le_trans _ (Nat.mul_le_mul_right _ hl)
  clear hc ht hmap hl hlk
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    change (delimit (bitEncode (enc a)) ++ bitEncode (l.map enc)).length ≤ _
    rw [List.length_append, length_delimit, List.length_cons, Nat.add_mul, one_mul]
    have := hb a
    omega

private theorem complete {i : DCJMedianInstance} {x : Bits} (hx : bitDecode x = some i)
    (hw : WellFormed i) (hf : DCJMedianFeasible i) :
    ∃ c, valid i c ∧ (bitEncode c).length ≤ 1000 * (x.length + 1) ^ 4 := by
  obtain ⟨M, hM, a, b, c, hk, ha, hb, hc⟩ := hf
  obtain ⟨m, rfl, hm⟩ := represent i M
  obtain ⟨p, hp, hpa, lp⟩ := short_route hw.2.1.2.2 hM ha
  obtain ⟨q, hq, hqb, lq⟩ := short_route hw.2.2.1.2.2 hM hb
  obtain ⟨r, hr, hrc, lr⟩ := short_route hw.2.2.2.2.2 hM hc
  refine ⟨(m, p, q, r), ⟨hw, hM, ?_, hp, hq, hr⟩, ?_⟩
  · exact (Nat.add_le_add (Nat.add_le_add hpa hqb) hrc).trans hk
  · have hn : numGenes i ≤ x.length := decoded_fst_list_length_le hx
    change (delimit (bitEncode m) ++ (delimit (bitEncode p) ++
      (delimit (bitEncode q) ++ bitEncode r))).length ≤ _
    simp only [List.length_append, length_delimit]
    apply le_trans _ (Nat.mul_le_mul_left 1000 (Nat.pow_le_pow_left (Nat.add_le_add_right hn 1) 4))
    unfold graphBound at hm lp lq lr
    nlinarith [Nat.zero_le (numGenes i ^ 3), Nat.zero_le (numGenes i ^ 4)]

/-- **DCJ MEDIAN for multichromosomal genomes belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem dcjMedian_mem_NP :
    dcjMedianDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 1000 * (Polynomial.X + 1) ^ 4, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := DCJMedianInstance) x with
  | none => simp [dcjMedianDec, verify, hx]
  | some i =>
    simp only [dcjMedianDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, hl⟩ := complete hx hw hf
      exact ⟨bitEncode c, by simpa using hl, by simp [verify, hx, bitDecode_bitEncode, hc]⟩
    · rintro ⟨w, _, h⟩
      cases hw : bitDecode (α := Cert) w with
      | none => simp [verify, hx, hw] at h
      | some c => exact sound (c := c) (by simpa [verify, hx, hw] using h)

end MetaMathlibExt.Complexity.NPComplete.DCJMedian

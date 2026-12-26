/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.LTLEventuallySatisfiabilityDefs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Flatten

/-!
# LTL(F) SATISFIABILITY belongs to NP

`ltlEventuallySatisfiability_mem_NP` uses a finite sequence of states with a repeating
suffix. A certificate records the truth sets on the stack after each postfix token.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.LTLEventuallySatisfiability

open Cslib.LTL
open MetaMathlibExt BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

section Helpers

private abbrev B := List Bool
private abbrev Row := List ℕ
private abbrev Stack := List Row
private abbrev Entry := Row × Stack
private abbrev Model := ℕ × Row × List (ℕ × Row)
private abbrev Cert := Model × List Entry

-- Work on decoded values, allowing every representation accepted by the decoder.
variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

private def Reads (f : α → β) : Prop :=
  ∃ r : B → B, IsPolyTime r ∧ ∀ s a, bitDecode s = some a → bitDecode (r s) = some (f a)

private def Tests (p : α → Prop) : Prop :=
  ∃ r : B → Bool, IsPolyTime r ∧ ∀ s a, bitDecode s = some a → (r s = true ↔ p a)

private theorem pid : IsPolyTime (fun s : B => s) := ⟨Turing.idComputableInPolyTime _⟩

private theorem rid : Reads (fun a : α => a) := ⟨_, pid, fun _ _ h => h⟩

private theorem rc (b : β) : Reads (fun _ : α => b) :=
  ⟨_, polyConst (bitEncode b), fun _ _ _ => bitDecode_bitEncode _⟩

private theorem rf {f : α → β × γ} (h : Reads f) : Reads (fun a => (f a).1) := by
  obtain ⟨r, hr, e⟩ := h
  exact ⟨_, hr.comp polyFirstFrame, fun s a hs => (decode_pair_fields (e s a hs)).1⟩

private theorem rs {f : α → β × γ} (h : Reads f) : Reads (fun a => (f a).2) := by
  obtain ⟨r, hr, e⟩ := h
  exact ⟨_, hr.comp polyAfterFrame, fun s a hs => (decode_pair_fields (e s a hs)).2⟩

private theorem splitList {s : B} {l : List β} {b : β} (hb : bitDecode [] = some b)
    (h : bitDecode s = some l) :
    bitDecode (firstFrame s) = some (l.headD b) ∧ bitDecode (afterFrame s) = some l.tail := by
  change (undelimitBlocks s).bind (List.mapM bitDecode) = some l at h
  obtain ⟨bs, hd, hm⟩ := Option.bind_eq_some_iff.mp h
  rw [blocks_decode_sound hd]
  have hh := List.mapM_eq_some_iff_forall₂.mp hm
  cases hh with
  | nil => exact ⟨hb, rfl⟩
  | cons he ht =>
    simp only [List.map_cons, List.flatten_cons, firstFrame_delimit, afterFrame_delimit,
      List.headD_cons, List.tail_cons]
    refine ⟨he, ?_⟩
    change (undelimitBlocks _).bind (List.mapM bitDecode) = _
    rw [undelimitBlocks_flatten_delimit, Option.bind_some]
    exact List.mapM_eq_some_iff_forall₂.mpr ht

private theorem rh {f : α → List β} {b : β} (h : Reads f) (hb : bitDecode [] = some b) :
    Reads (fun a => (f a).headD b) := by
  obtain ⟨r, hr, e⟩ := h
  exact ⟨_, hr.comp polyFirstFrame, fun s a hs => (splitList hb (e s a hs)).1⟩

private theorem rt {f : α → List β} (h : Reads f) :
    Reads (fun a => (f a).tail) := by
  obtain ⟨r, hr, e⟩ := h
  refine ⟨_, hr.comp polyAfterFrame, fun s a hs => ?_⟩
  have hd := e s a hs
  change (undelimitBlocks _).bind (List.mapM bitDecode) = some (f a) at hd
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hd
  dsimp only [Function.comp_apply]
  rw [blocks_decode_sound hb]
  generalize f a = l at hm ⊢
  cases List.mapM_eq_some_iff_forall₂.mp hm with
  | nil => rfl
  | cons he ht =>
    simp only [List.map_cons, List.flatten_cons, afterFrame_delimit, List.tail_cons]
    change (undelimitBlocks _).bind (List.mapM bitDecode) = _
    rw [undelimitBlocks_flatten_delimit, Option.bind_some]
    exact List.mapM_eq_some_iff_forall₂.mpr ht

private theorem ta {p q : α → Prop} (hp : Tests p) (hq : Tests q) :
    Tests (fun a => p a ∧ q a) := by
  obtain ⟨_, h, e⟩ := hp
  obtain ⟨_, k, d⟩ := hq
  exact ⟨_, combine Bool.and h k, fun s a hs => by simp only [Bool.and_eq_true, e s a hs, d s a hs]⟩

private theorem tn {p : α → Prop} (hp : Tests p) : Tests (fun a => ¬p a) := by
  obtain ⟨_, h, e⟩ := hp
  exact ⟨_, polyNotB h, fun s a hs => by simp [← e s a hs]⟩

private theorem tor {p q : α → Prop} (hp : Tests p) (hq : Tests q) :
    Tests (fun a => p a ∨ q a) := by
  obtain ⟨_, h, e⟩ := hp
  obtain ⟨_, k, d⟩ := hq
  exact ⟨_, combine Bool.or h k, fun s a hs => by simp only [Bool.or_eq_true, e s a hs, d s a hs]⟩

private theorem ti {p q : α → Prop} (hp : Tests p) (hq : Tests q) :
    Tests (fun a => p a ↔ q a) := by
  simpa only [iff_iff_implies_and_implies, imp_iff_not_or] using
    ta (tor (tn hp) hq) (tor (tn hq) hp)

private theorem pairDecode {x y : B} {a : α} {b : β} (h : bitDecode x = some a)
    (k : bitDecode y = some b) : bitDecode (delimit x ++ y) = some (a, b) := by
  change (match undelimit (delimit x ++ y) with
    | none => none
    | some (u, v) => match bitDecode (α := α) u, bitDecode (α := β) v with
      | some i, some j => some (i, j)
      | _, _ => none) = _
  simp [h, k]

private theorem tex {f : α → List β} {p : α → β → Prop}
    (hf : Reads f) (hp : Tests (fun a : α × β => p a.1 a.2)) :
    Tests (fun a => ∃ b ∈ f a, p a b) := by
  classical
  obtain ⟨r, hr, e⟩ := hf
  obtain ⟨u, hu, d⟩ := hp
  let P := fun c b => u (delimit c ++ b)
  have ht : IsPolyTime (fun s => P (firstFrame s) (afterFrame s)) :=
    (polyPack polyFirstFrame polyAfterFrame).comp hu
  refine ⟨_, polyAnyF ht pid hr, fun s a hs => ?_⟩
  rw [anyF_decode (Q := fun b => decide (p a b)) (e s a hs) (by
    intro b y hy
    have he := pairDecode hs hy
    exact Bool.eq_iff_iff.mpr ((d _ _ he).trans (by simp)))]
  simp

private theorem tall {f : α → List β} {p : α → β → Prop}
    (hf : Reads f) (hp : Tests (fun a : α × β => p a.1 a.2)) :
    Tests (fun a => ∀ b ∈ f a, p a b) := by
  simpa using tn (tex (p := fun a b => ¬p a b) hf (tn hp))

private theorem tlt {f g : α → ℕ} (hf : Reads f) (hg : Reads g) :
    Tests (fun a => f a < g a) := by
  obtain ⟨_, h, e⟩ := hf
  obtain ⟨_, k, d⟩ := hg
  refine ⟨_, polyNatLt h k, fun s a hs => ?_⟩
  rw [decide_eq_true_eq, show decodeNat _ = f a from Option.some.inj (e s a hs),
    show decodeNat _ = g a from Option.some.inj (d s a hs)]

private theorem teq {f g : α → ℕ} (hf : Reads f) (hg : Reads g) :
    Tests (fun a => f a = g a) := by
  obtain ⟨_, h, e⟩ := hf
  obtain ⟨_, k, d⟩ := hg
  refine ⟨_, polyNatEq h k, fun s a hs => ?_⟩
  rw [decide_eq_true_eq, show decodeNat _ = f a from Option.some.inj (e s a hs),
    show decodeNat _ = g a from Option.some.inj (d s a hs)]

private theorem tmem {f : α → ℕ} {g : α → Row} (hf : Reads f) (hg : Reads g) :
    Tests (fun a => f a ∈ g a) := by
  simpa using tex (p := fun a b => b = f a) hg (teq (rs rid) (by
    obtain ⟨_, h, e⟩ := hf
    exact ⟨_, polyFirstFrame.comp h, fun s a hs => e _ _ (decode_pair_fields hs).1⟩))


omit [BitstringEncoding α] in
private theorem listEq (x y : List α) :
    (x.length = y.length ∧ ∀ z ∈ x.zip y, z.1 = z.2) ↔ x = y := by
  induction x generalizing y with
  | nil => cases y <;> simp
  | cons a x ih =>
    cases y with
    | nil => simp
    | cons b y => simp [← ih, and_left_comm]

private theorem listTest (h : Tests (fun a : α × α => a.1 = a.2))
    {f g : β → List α} (hf : Reads f) (hg : Reads g) :
    Tests (fun a => f a = g a) := by
  classical
  obtain ⟨r, hr, e⟩ := hf
  obtain ⟨u, hu, d⟩ := hg
  obtain ⟨v, hv, h⟩ := h
  let P := fun (_ : B) x y => v (delimit x ++ y)
  have ht : IsPolyTime (fun s => P (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s))) :=
    (polyPack (polyAfterFrame.comp polyFirstFrame) (polyAfterFrame.comp polyAfterFrame)).comp hv
  refine ⟨_, polyAll2 ht pid hr hu, fun s a hs => ?_⟩
  rw [all2_decode (Q := fun i j => decide (i = j)) (e s a hs) (d s a hs) (by
    intro x y i j hi hj
    exact Bool.eq_iff_iff.mpr ((h _ _ (pairDecode hi hj)).trans (by simp)))]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, listEq]

private theorem trEq {f g : α → Row} (hf : Reads f) (hg : Reads g) :
    Tests (fun a => f a = g a) :=
  listTest (teq (rf rid) (rs rid)) hf hg

private theorem tsEq {f g : α → Stack} (hf : Reads f) (hg : Reads g) :
    Tests (fun a => f a = g a) :=
  listTest (trEq (rf rid) (rs rid)) hf hg

private def reach (m i j : ℕ) : Prop := ¬j < i ∨ ¬j < m

private def label (M : Model) (i k : ℕ) : Prop :=
  ∃ p ∈ M.2.2, p.1 = i ∧ k ∈ p.2

private def nextRow (M : Model) (k : ℕ) (S : Stack) (i : ℕ) : Prop :=
  (k = 0 ∧ i ∈ S.tail.headD [] ∧ i ∈ S.headD []) ∨
  (k = 1 ∧ i ∉ S.headD []) ∨
  (k = 2 ∧ ∃ j ∈ M.2.1, reach M.1 i j ∧ j ∈ S.headD []) ∨
  (2 < k ∧ label M i k)

private def step (M : Model) (k : ℕ) (S T : Stack) : Prop :=
  T ≠ [] ∧
  ((k = 0 ∧ S ≠ [] ∧ S.tail ≠ [] ∧ T.tail = S.tail.tail) ∨
   ((k = 1 ∨ k = 2) ∧ S ≠ [] ∧ T.tail = S.tail) ∨
   (2 < k ∧ T.tail = S)) ∧
  ∀ i ∈ M.2.1, i ∈ T.headD [] ↔ nextRow M k S i

private def valid (M : Model) (L : List Entry) (e : Entry) : Prop :=
  (e.1 = [] ∧ e.2.tail = [] ∧ 0 ∈ e.2.headD []) ∨
  (e.1 ≠ [] ∧ ∃ d ∈ L, d.1 = e.1.tail ∧ step M (e.1.headD 0) e.2 d.2)

private def check (x : Row) (c : Cert) : Prop :=
  0 ∈ c.1.2.1 ∧ c.1.1 ∈ c.1.2.1 ∧
  (∃ e ∈ c.2, e.1 = x ∧ e.2 = []) ∧ ∀ e ∈ c.2, valid c.1 c.2 e

set_option maxHeartbeats 1600000 in
-- The nested list quantifiers generate a separate polynomial-time proof for each projection.
private theorem checkTest : Tests (fun a : Row × Cert => check a.1 a.2) := by
  unfold check valid step nextRow reach label
  repeat' first
    | apply ta
    | apply tor
    | apply ti
    | apply tex
    | apply tall
    | apply tn
    | apply tmem
    | apply tlt
    | apply teq
    | apply trEq
    | apply tsEq
    | exact rid
    | apply rf
    | apply rs
    | apply rt
    | apply rh
    | exact rc _
    | rfl


private theorem verifier :
    ∃ V : B × B → Bool, IsPolyTime V ∧ ∀ x w, V (x, w) = true ↔
      ∃ i c, bitDecode x = some i ∧ bitDecode w = some c ∧ check i c := by
  obtain ⟨r, hr, er⟩ := checkTest
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hR := polyDecodable_list polyDecodable_nat
  have hC : PolyDecodable Cert := by
    repeat' first | apply polyDecodable_prod | apply polyDecodable_list | exact polyDecodable_nat
  let V := fun q : B × B => (bitDecode (α := Row) q.1).isSome &&
    (bitDecode (α := Cert) q.2).isSome && r (delimit q.1 ++ q.2)
  refine ⟨V, polyFromRaw (combine Bool.and (combine Bool.and (hR _ hX) (hC _ hW))
    ((polyPack hX hW).comp hr)) ?_, ?_⟩
  · rintro ⟨x, w⟩
    have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
    simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
      StreamScan.unframeBits_encode, V]
  · intro x w
    cases hx : bitDecode (α := Row) x with
    | none => simp [V, hx]
    | some i =>
      cases hw : bitDecode (α := Cert) w with
      | none => simp [V, hw]
      | some c => simp [V, hx, hw, er _ _ (pairDecode hx hw)]

private abbrev World := Cslib.ωSequence (Set ℕ)
private abbrev F := Formula ℕ
private abbrev holds (w : World) (t : ℕ) (f : F) :=
  Word.SatisfiesAt (fun s a => a ∈ s) w t f

-- Unroll a possibly sparse set of indices. Gaps before the loop repeat the preceding
-- state. Gaps inside the loop repeat its first state.
private theorem unroll (m : ℕ) (W : Row) (hz : 0 ∈ W) (hm : m ∈ W) :
    ∃ u : ℕ → ℕ, u 0 = 0 ∧ (∀ t, u t ∈ W) ∧
      ∀ t j, (∃ d, u (t + d) = j) ↔ j ∈ W ∧ reach m (u t) j := by
  let D := W.toFinset.sup id + 1
  let A := fun t : ℕ => W.toFinset.filter (· ≤ t)
  have ne (t : ℕ) : (A t).Nonempty := ⟨0, by simp [A, hz]⟩
  let p := fun t => (A t).max' (ne t)
  have hp (t) : p t ∈ W ∧ p t ≤ t := by
    simpa only [A, Finset.mem_filter, List.mem_toFinset] using (Finset.max'_mem (A t) (ne t))
  have ge (t j) (hj : j ∈ W) (h : j ≤ t) : j ≤ p t :=
    Finset.le_max' _ j (by simp [A, hj, h])
  let u := fun t => if t < m then p t else
    if t % D ∈ W ∧ m ≤ t % D then t % D else m
  have mem (t) : u t ∈ W := by
    unfold u
    split
    · exact (hp t).1
    · split
      · exact (by assumption : t % D ∈ W ∧ m ≤ t % D).1
      · exact hm
  have loop (t) (ht : m ≤ t) : m ≤ u t := by
    simp only [u, not_lt.mpr ht, ↓reduceIte]
    split <;> omega
  refine ⟨u, ?_, mem, fun t j => ?_⟩
  · have h := (hp 0).2
    by_cases h0 : m = 0
    · simp [u, h0, hz]
    · simp [u, Nat.pos_of_ne_zero h0, Nat.eq_zero_of_le_zero h]
  · unfold reach
    constructor
    · rintro ⟨d, rfl⟩
      refine ⟨mem _, ?_⟩
      by_cases h : t + d < m
      · have ht : t < m := by omega
        simp only [u, ht, h, ↓reduceIte]
        exact Or.inl (not_lt.mpr (ge _ _ (hp t).1 (by have := (hp t).2; omega)))
      · exact Or.inr (not_lt.mpr (loop _ (by omega)))
    · rintro ⟨hj, hr⟩
      by_cases h : j < m
      · have ht : t < m := by
          by_contra! ht
          have := loop t ht
          omega
        have hpt : p t ≤ j := by simp only [u, ht, ↓reduceIte] at hr; omega
        by_cases he : p t = j
        · exact ⟨0, by simp [u, ht, he]⟩
        have htj : t ≤ j := by
          by_contra! hn
          have := ge t j hj hn.le
          omega
        refine ⟨j - t, ?_⟩
        rw [Nat.add_sub_of_le htj]
        simp only [u, h, ↓reduceIte]
        exact le_antisymm (hp j).2 (ge _ _ hj le_rfl)
      · have hjD : j < D := Nat.lt_succ_of_le
          (Finset.le_sup (f := id) (List.mem_toFinset.mpr hj))
        have ht : t ≤ j + t * D := by have := Nat.le_mul_of_pos_right t (by omega : 0 < D); omega
        refine ⟨j + t * D - t, ?_⟩
        rw [Nat.add_sub_of_le ht]
        simp [u, show ¬j + t * D < m by omega, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt hjD, hj, not_lt.mp h]

private def word (M : Model) (u : ℕ → ℕ) : World :=
  ⟨fun t => {k | label M (u t) (k + 3)}⟩

private def rep (M : Model) (u : ℕ → ℕ) (f : F) (r : Row) :=
  ∀ t, holds (word M u) t f ↔ u t ∈ r

private theorem soundTrace (M : Model) (L : List Entry) (hv : ∀ e ∈ L, valid M L e)
    (u : ℕ → ℕ) (hz : u 0 = 0) (hm : ∀ t, u t ∈ M.2.1)
    (hu : ∀ t j, (∃ d, u (t + d) = j) ↔ j ∈ M.2.1 ∧ reach M.1 (u t) j)
    (x : Row) (S : Stack) (A : List F) (he : (x, S) ∈ L) (ha : List.Forall₂ (rep M u) A S) :
    ∃ f, parse x A = some f ∧ holds (word M u) 0 f := by
  induction x generalizing S A with
  | nil =>
    have h := hv _ he
    have h : S.tail = [] ∧ 0 ∈ S.headD [] := by simpa [valid] using h
    cases ha with
    | nil => simp at h
    | cons hf hs =>
      cases hs with
      | nil => exact ⟨_, rfl, (hf 0).mpr (by simpa [hz] using h.2)⟩
      | cons => simp at h
  | cons k x ih =>
    have h := hv _ he
    simp only [valid, List.cons_ne_nil, false_and, false_or, ne_eq, not_false_eq_true,
      true_and, List.tail_cons, List.headD_cons, step] at h
    obtain ⟨⟨y, T⟩, hd, rfl, ht, shape, truth⟩ := h
    cases T with
    | nil => contradiction
    | cons r T =>
      have hr (t) := truth _ (hm t)
      rcases k with _ | _ | _ | k
      · cases ha with
        | nil => simp at shape
        | cons hg hs =>
          cases hs with
          | nil => simp at shape
          | cons hf hs =>
            have eq := (shape.resolve_right (by simp)).2.2.2
            simp only [List.tail_cons] at eq
            subst T
            refine ih _ (.and _ _ :: _) hd (.cons ?_ hs)
            intro t
            simpa [nextRow, holds, Word.SatisfiesAt, Word.Satisfies.and_iff,
              ← hf t, ← hg t] using (hr t).symm
      · cases ha with
        | nil => simp at shape
        | cons hf hs =>
          have eq := ((shape.resolve_left (by simp)).resolve_right (by simp)).2.2
          simp only [List.tail_cons] at eq
          subst T
          refine ih _ (.not _ :: _) hd (.cons ?_ hs)
          intro t
          simp only [holds, Word.SatisfiesAt, Word.Satisfies.not_iff]
          simpa [nextRow, ← hf t, holds, Word.SatisfiesAt] using (hr t).symm
      · cases ha with
        | nil => simp at shape
        | cons hf hs =>
          have eq := ((shape.resolve_left (by simp)).resolve_right (by simp)).2.2
          simp only [List.tail_cons] at eq
          subst T
          refine ih _ (.eventually _ :: _) hd (.cons ?_ hs)
          intro t
          rw [holds, Word.satisfiesAt_eventually]
          have ht' := hr t
          have aux (a : Row) (S : Stack) : nextRow M 2 (a :: S) (u t) ↔
              ∃ j ∈ M.2.1, reach M.1 (u t) j ∧ j ∈ a := by simp [nextRow]
          simp only [List.headD_cons, aux] at ht'
          rw [ht']
          constructor
          · rintro ⟨d, hd'⟩
            exact ⟨_, hm _, ((hu t _).mp ⟨d, rfl⟩).2, (hf _).mp hd'⟩
          · rintro ⟨j, hj, hj', hh⟩
            obtain ⟨d, rfl⟩ := (hu t j).mpr ⟨hj, hj'⟩
            exact ⟨d, (hf _).mpr hh⟩
      · have eq := ((shape.resolve_left (by simp)).resolve_left (by simp)).2
        simp only [List.tail_cons] at eq
        subst T
        refine ih _ (.atom k :: _) hd (.cons ?_ ha)
        intro t
        rw [holds, Word.satisfiesAt_atom]
        change label M (u t) (k + 3) ↔ u t ∈ r
        simpa [nextRow, Nat.add_assoc] using (hr t).symm


private theorem sound {x : Row} {c : Cert} (h : check x c) :
    WellFormed x ∧ LTLEventuallySatisfiabilityFeasible x := by
  obtain ⟨hz, hm, ⟨⟨y, S⟩, he, rfl, rfl⟩, hv⟩ := h
  obtain ⟨u, h0, hu, hr⟩ := unroll _ _ hz hm
  obtain ⟨f, hp, hf⟩ := soundTrace c.1 c.2 hv u h0 hu hr y [] [] he .nil
  exact ⟨by simp [WellFormed, hp], f, hp, _, hf⟩

-- Beyond a common cutoff, each operand of F has either disappeared or recurs
-- arbitrarily late. One representative per operand then suffices.
private theorem cutoff (w : World) (fs : List F) :
    ∃ b : ℕ, ∀ f ∈ fs, (∀ t ≥ b, ¬holds w t f) ∨ ∀ t, ∃ j ≥ t, holds w j f := by
  induction fs with
  | nil => exact ⟨0, by simp⟩
  | cons f fs ih =>
    obtain ⟨b, hb⟩ := ih
    by_cases h : ∀ t, ∃ j ≥ t, holds w j f
    · exact ⟨b, by simpa only [List.forall_mem_cons] using And.intro (Or.inr h) hb⟩
    push Not at h
    obtain ⟨a, ha⟩ := h
    refine ⟨max a b, ?_⟩
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact Or.inl fun t ht => ha t (by omega)
    · exact (hb g hg).imp_left fun h' t ht => h' t (by omega)

private theorem samples (w : World) (fs : List F) (b : ℕ)
    (hb : ∀ f ∈ fs, (∀ t ≥ b, ¬holds w t f) ∨ ∀ t, ∃ j ≥ t, holds w j f) :
    ∃ S : Finset ℕ, S.card ≤ fs.length ∧ ∀ f ∈ fs, ∀ t,
      holds w t (.eventually f) ↔ ∃ j ∈ S, reach b t j ∧ holds w j f := by
  classical
  have pick (f) (hf : f ∈ fs) : ∃ j, ∀ t, holds w t (.eventually f) →
      reach b t j ∧ holds w j f := by
    rcases hb f hf with h | h
    · let A := (Finset.range b).filter fun j => holds w j f
      by_cases hn : A.Nonempty
      · refine ⟨A.max' hn, fun t ht => ?_⟩
        rw [holds, Word.satisfiesAt_eventually] at ht
        obtain ⟨d, hd⟩ := ht
        have hl : t + d < b := by
          by_contra! hl
          exact h _ hl hd
        have hle := Finset.le_max' A (t + d) (by simp [A, hl, hd, holds])
        exact ⟨Or.inl (by omega), (Finset.mem_filter.mp (A.max'_mem hn)).2⟩
      · refine ⟨0, fun t ht => ?_⟩
        rw [holds, Word.satisfiesAt_eventually] at ht
        obtain ⟨d, hd⟩ := ht
        have hl : t + d < b := by
          by_contra! hl
          exact h _ hl hd
        exact (hn ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hl, hd⟩⟩).elim
    · obtain ⟨j, hj, h'⟩ := h b
      exact ⟨j, fun _ _ => ⟨Or.inr (not_lt.mpr hj), h'⟩⟩
  choose! r hr using pick
  refine ⟨fs.toFinset.image r, Finset.card_image_le.trans (List.toFinset_card_le fs), ?_⟩
  intro f hf t
  constructor
  · exact fun h => ⟨r f, Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hf), hr f hf t h⟩
  · rintro ⟨j, _, hj, h⟩
    rw [holds, Word.satisfiesAt_eventually]
    suffices ∃ k ≥ t, holds w k f by
      obtain ⟨k, hk, hk'⟩ := this
      exact ⟨k - t, by rwa [Nat.add_sub_of_le hk]⟩
    rcases hb f hf with ha | ha
    · have hl : j < b := by by_contra! hl; exact ha _ hl h
      unfold reach at hj
      exact ⟨j, by omega, h⟩
    · exact ha t


private def accurate (w : World) (fs : List F) (x : Row) (M : Model) (v : ℕ → ℕ) :=
  v 0 = 0 ∧ 0 ∈ M.2.1 ∧ M.1 ∈ M.2.1 ∧
  (∀ k, k + 3 ∈ x → ∀ i ∈ M.2.1, label M i (k + 3) ↔ k ∈ w (v i)) ∧
  ∀ f ∈ fs, ∀ i ∈ M.2.1, holds w (v i) (.eventually f) ↔
    ∃ j ∈ M.2.1, reach M.1 i j ∧ holds w (v j) f

private theorem smallModel (w : World) (fs : List F) (x : Row) :
    ∃ M v, accurate w fs x M v ∧ M.2.1.length ≤ fs.length + 2 ∧
      (∀ i ∈ M.2.1, i < fs.length + 2) ∧ M.2.2.length ≤ fs.length + 2 ∧
      ∀ p ∈ M.2.2, p.1 < fs.length + 2 ∧ p.2.Sublist x := by
  classical
  obtain ⟨b, hb⟩ := cutoff w fs
  obtain ⟨S, hS, hs⟩ := samples w fs b hb
  let A := insert 0 (insert b S)
  have hcard : A.card ≤ fs.length + 2 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ hS)))
  let e := A.orderIsoOfFin rfl
  have hz : 0 ∈ A := by simp [A]
  have hb' : b ∈ A := by simp [A]
  let m := e.symm ⟨b, hb'⟩
  let v := fun i : ℕ => if h : i < A.card then (e ⟨i, h⟩).val else 0
  have ev (i : Fin A.card) : v i = (e i).val := by simp [v, i.isLt]
  have vm : v m = b := by rw [ev]; simp [m]
  have vs (i j : ℕ) (hi : i < A.card) (hj : j < A.card) : v i < v j ↔ i < j := by
    rw [ev ⟨i, hi⟩, ev ⟨j, hj⟩]
    exact e.lt_iff_lt
  have vz : v 0 = 0 := by
    let z := e.symm ⟨0, hz⟩
    have vv : v z = 0 := by rw [ev]; simp [z]
    have := (vs z 0 z.isLt (Finset.card_pos.mpr ⟨0, hz⟩)).not.mpr (Nat.not_lt_zero _)
    omega
  let W := List.range A.card
  let row := fun i => x.filter fun k => decide (k - 3 ∈ w (v i))
  let M : Model := (m, W, W.map fun i => (i, row i))
  have hw (i) : i ∈ W ↔ i < A.card := List.mem_range
  refine ⟨M, v, ⟨vz, (hw _).mpr (Finset.card_pos.mpr ⟨0, hz⟩), (hw _).mpr m.isLt,
    ?_, ?_⟩, by simpa [M, W] using hcard, fun i hi => ((hw i).mp hi).trans_le hcard,
    by simpa [M, W] using hcard, ?_⟩
  · intro k hk i hi
    simp [label, M, row, hk, show i ∈ W from hi]
  · intro f hf i hi
    have hi' := (hw i).mp hi
    rw [hs f hf]
    constructor
    · rintro ⟨j, hj, hr, hh⟩
      let a := e.symm ⟨j, by simp [A, hj]⟩
      have va : v a = j := by rw [ev]; simp [a]
      refine ⟨a, (hw _).mpr a.isLt, ?_, by rwa [va]⟩
      change reach m i a
      simpa only [reach, ← va, ← vm, vs _ _ a.isLt hi', vs _ _ a.isLt m.isLt] using hr
    · rintro ⟨j, hj, hr, hh⟩
      have hj' := (hw j).mp hj
      have hreach : reach b (v i) (v j) := by
        rw [← vm]
        simp only [reach, vs _ _ hj' hi', vs _ _ hj' m.isLt]
        exact hr
      apply (hs f hf _).mp
      rw [holds, Word.satisfiesAt_eventually]
      have hl : v i ≤ v j ∨ ∀ t, ∃ k ≥ t, holds w k f := by
        rcases hb f hf with ha | ha
        · have hlt : v j < b := by by_contra! h; exact ha _ h hh
          unfold reach at hreach
          exact Or.inl (by omega)
        · exact Or.inr ha
      rcases hl with h | h
      · exact ⟨v j - v i, by rwa [Nat.add_sub_of_le h]⟩
      · obtain ⟨k, hk, hk'⟩ := h (v i)
        exact ⟨k - v i, by rwa [Nat.add_sub_of_le hk]⟩
  · intro p hp
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
    exact ⟨((hw _).mp hi).trans_le hcard, List.filter_sublist⟩


open Classical in
private noncomputable def truthSet (w : World) (M : Model) (v : ℕ → ℕ) (f : F) :=
  M.2.1.filter fun i => decide (holds w (v i) f)

private theorem memTruth (w : World) (M : Model) (v : ℕ → ℕ) (f : F) (i : ℕ) :
    i ∈ truthSet w M v f ↔ i ∈ M.2.1 ∧ holds w (v i) f := by
  classical
  simp [truthSet]

private theorem advance {x : Row} {k : ℕ} {A : List F} {f : F}
    (hp : parse (k :: x) A = some f) (w : World) :
    ∃ (A' : List F) (g : F), parse x A' = some f ∧ A'.length ≤ A.length + 1 ∧
      ∀ M v, accurate w [g] (k :: x) M v →
        step M k (A.map (truthSet w M v)) (A'.map (truthSet w M v)) := by
  rcases k with _ | _ | _ | k
  · match A with
    | [] | [_] => simp [parse] at hp
    | a :: b :: A =>
      refine ⟨.and b a :: A, .top, hp, by simp, fun M v _ => ?_⟩
      simp only [step, List.map_cons]
      refine ⟨by simp, by simp, fun i hi => ?_⟩
      simp [nextRow, memTruth, hi, holds, Word.SatisfiesAt, Word.Satisfies.and_iff]
  · match A with
    | [] => simp [parse] at hp
    | a :: A =>
      refine ⟨.not a :: A, .top, hp, by simp, fun M v _ => ?_⟩
      simp only [step, List.map_cons]
      refine ⟨by simp, by simp, fun i hi => ?_⟩
      simp [nextRow, memTruth, hi, holds, Word.SatisfiesAt, Word.Satisfies.not_iff]
  · match A with
    | [] => simp [parse] at hp
    | a :: A =>
      refine ⟨.eventually a :: A, a, hp, by simp, fun M v h => ?_⟩
      simp only [step, List.map_cons]
      refine ⟨by simp, by simp, fun i hi => ?_⟩
      simp only [nextRow, List.headD_cons, memTruth, hi, true_and,
        h.2.2.2.2 a (by simp) i hi]
      simp [and_assoc, and_comm]
  · refine ⟨.atom k :: A, .top, hp, by simp, fun M v h => ?_⟩
    simp only [step, List.map_cons]
    refine ⟨by simp, by simp, fun i hi => ?_⟩
    have hl := h.2.2.2.1 k (by simp) i hi
    simpa [nextRow, memTruth, hi, holds, Word.satisfiesAt_atom] using hl.symm

private theorem makeTrace {f : F} {w : World} (hw : holds w 0 f) (x : Row) (A : List F)
    (hp : parse x A = some f) :
    ∃ fs : List F, fs.length ≤ x.length ∧ ∀ M v, accurate w fs x M v →
      ∃ L : List Entry, L.length ≤ x.length + 1 ∧ (x, A.map (truthSet w M v)) ∈ L ∧
        (∀ e ∈ L, valid M L e) ∧ ∀ e ∈ L, e.1.Sublist x ∧
          e.2.length ≤ A.length + x.length ∧ ∀ r ∈ e.2, r.Sublist M.2.1 := by
  induction x generalizing A with
  | nil =>
    match A with
    | [] | _ :: _ :: _ => simp [parse] at hp
    | [a] =>
      have h : a = f := Option.some.inj hp
      subst a
      refine ⟨[], le_rfl, fun M v ha =>
        ⟨[([], [truthSet w M v f])], le_rfl, by simp, ?_, ?_⟩⟩
      · simpa [valid, memTruth, ha.1, ha.2.1] using hw
      · simp [truthSet, List.filter_sublist]
  | cons k x ih =>
    obtain ⟨A', g, hp', hl, hstep⟩ := advance hp w
    obtain ⟨fs, hfs, h⟩ := ih A' hp'
    refine ⟨g :: fs, Nat.succ_le_succ hfs, fun M v ha => ?_⟩
    obtain ⟨h0, hz, hm, hlabel, hF⟩ := ha
    have hs := hstep M v ⟨h0, hz, hm, hlabel, fun a ha =>
      hF a (by simp only [List.mem_singleton] at ha; simp [ha])⟩
    obtain ⟨L, hlen, hmem, hv, hb⟩ := h M v ⟨h0, hz, hm,
      fun j hj => hlabel j (List.mem_cons_of_mem _ hj),
      fun a ha => hF a (List.mem_cons_of_mem _ ha)⟩
    let e := (k :: x, A.map (truthSet w M v))
    refine ⟨e :: L, Nat.succ_le_succ hlen, List.mem_cons_self, ?_, ?_⟩
    · intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact Or.inr ⟨List.cons_ne_nil _ _, _, List.mem_cons_of_mem _ hmem, rfl, hs⟩
      · rcases hv d hd with h' | ⟨hne, d', hd', htail, hs'⟩
        · exact Or.inl h'
        · exact Or.inr ⟨hne, d', List.mem_cons_of_mem _ hd', htail, hs'⟩
    · intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · refine ⟨List.Sublist.refl _, by simp [e], ?_⟩
        intro r hr
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp hr
        exact List.filter_sublist
      · obtain ⟨hsub, hsize, hrows⟩ := hb d hd
        exact ⟨hsub.cons _, by simp only [List.length_cons]; omega, hrows⟩


-- Framing doubles the payload length and adds one terminator.
private def pairCost {R : Type} [Semiring R] (a b : R) := 2 * a + 1 + b

private def listCost {R : Type} [Semiring R] (n a : R) := n * (2 * a + 1)

private def budget {R : Type} [Semiring R] (x : R) :=
  let n := x + 2
  let row := listCost n n
  let input := 3 * x
  let labels := listCost n (pairCost n input)
  let model := pairCost n (pairCost row labels)
  let trace := listCost n (pairCost input (listCost n row))
  pairCost model trace

private theorem pairBound {a : α} {b : β} {m n : ℕ}
    (ha : (bitEncode a).length ≤ m) (hb : (bitEncode b).length ≤ n) :
    (bitEncode (a, b)).length ≤ pairCost m n := by
  change (delimit (bitEncode a) ++ bitEncode b).length ≤ 2 * m + 1 + n
  rw [List.length_append, length_delimit]
  omega

private theorem listBound {l : List α} {n m : ℕ} (hl : l.length ≤ n)
    (h : ∀ a ∈ l, (bitEncode a).length ≤ m) :
    (bitEncode l).length ≤ listCost n m := by
  change _ ≤ n * (2 * m + 1)
  refine Nat.le_trans ?_ (Nat.mul_le_mul_right (2 * m + 1) hl)
  clear hl
  induction l with
  | nil =>
    change 0 ≤ _
    exact Nat.zero_le _
  | cons a l ih =>
    have ha := h a List.mem_cons_self
    have ht := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    change (delimit (bitEncode a) ++ bitEncode l).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons, add_mul, one_mul]
    omega

private theorem subBound {l r : Row} (h : l.Sublist r) :
    (bitEncode l).length ≤ (bitEncode r).length := by
  change ((l.map bitEncode).map delimit).flatten.length ≤
    ((r.map bitEncode).map delimit).flatten.length
  exact ((h.map bitEncode).map delimit).flatten.length_le

private theorem complete {x : B} {i : Row} (hx : bitDecode x = some i)
    (h : LTLEventuallySatisfiabilityFeasible i) :
    ∃ c, check i c ∧ (bitEncode c).length ≤ budget x.length := by
  obtain ⟨f, hp, w, hw⟩ := h
  obtain ⟨fs, hf, build⟩ := makeTrace (w := w) (f := f) hw i [] hp
  obtain ⟨M, v, ha, hW, hidx, hl, hlab⟩ := smallModel w fs i
  obtain ⟨L, hL, hstart, hv, hb⟩ := build M v ha
  refine ⟨(M, L), ⟨ha.2.1, ha.2.2.1, ⟨_, hstart, rfl, rfl⟩, hv⟩, ?_⟩
  have hi := decoded_list_length_le hx
  have hin := decoded_list_nat_encode_length_le hx
  have small (j : ℕ) (hj : j < fs.length + 2) :
      (bitEncode j).length ≤ x.length + 2 := by
    rw [BinaryNatEncoding.length_bitEncode]
    exact Nat.size_le.mpr (lt_trans (by omega : j < x.length + 2)
      (Nat.lt_two_pow_self))
  have row : (bitEncode M.2.1).length ≤ listCost (x.length + 2) (x.length + 2) :=
    listBound (by omega) fun j hj => small j (hidx j hj)
  refine pairBound (pairBound (small _ (hidx _ ha.2.2.1))
    (pairBound row (listBound (hl.trans (by omega)) ?_))) (listBound (by omega) ?_)
  · intro p hmem
    obtain ⟨hj, hsub⟩ := hlab p hmem
    exact pairBound (small _ hj) ((subBound hsub).trans hin)
  · intro e he
    obtain ⟨hsub, hlen, hrows⟩ := hb e he
    simp only [List.length_nil, zero_add] at hlen
    exact pairBound ((subBound hsub).trans hin) (listBound (by omega) fun r hr =>
      (subBound (hrows r hr)).trans row)

end Helpers

/-- **LTL(F) SATISFIABILITY belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem ltlEventuallySatisfiability_mem_NP :
    ltlEventuallySatisfiabilityDec ∈ Cslib.Complexity.NP
    := by
  classical
  obtain ⟨V, hV, hv⟩ := verifier
  refine ⟨budget Polynomial.X, V, hV, fun x => ?_⟩
  have he : (budget (Polynomial.X : Polynomial ℕ)).eval x.length = budget x.length := by
    simp [budget, listCost, pairCost]
  rw [he]
  cases hx : bitDecode (α := Row) x with
  | none => simp [ltlEventuallySatisfiabilityDec, hx, hv]
  | some i =>
    simp only [ltlEventuallySatisfiabilityDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨_, h⟩
      obtain ⟨c, hc, hb⟩ := complete hx h
      exact ⟨bitEncode c, hb, (hv _ _).mpr ⟨i, c, hx, bitDecode_bitEncode _, hc⟩⟩
    · rintro ⟨w, _, hw⟩
      obtain ⟨j, c, hj, _, hc⟩ := (hv x w).mp hw
      have hij := Option.some.inj (hx.symm.trans hj)
      exact hij.symm ▸ sound hc

end MetaMathlibExt.Complexity.NPComplete.LTLEventuallySatisfiability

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
import CSLibExt.Complexity.NPComplete.BusRoutingMemNP
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Complexity.NPComplete.KAnonymityMemNP
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Data.Finset.Sort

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
open DecodedInputTests
open Decoded (listSize pairSize list_bound pair_bound)
open Cslib.Complexity.PolyTimeKit (length_bitEncode_sublist)

section Helpers

private abbrev B := List Bool
private abbrev Row := List ℕ
private abbrev Stack := List Row
private abbrev Entry := Row × Stack
private abbrev Model := ℕ × Row × List (ℕ × Row)
private abbrev Cert := Model × List Entry

-- Work on decoded values, allowing every representation accepted by the decoder.
variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

private theorem readsHead {f : α → List β} {b : β} (h : Reads f) :
    Reads (fun a => (f a).headD b) := by
  simpa only [List.headD_eq_head?_getD, List.head?_eq_getElem?, List.getD] using!
    Decoded.Readable.get h (.const 0) b

private theorem readsTail {f : α → List β} (h : Reads f) :
    Reads (fun a => (f a).tail) := by
  obtain ⟨r, hr, e⟩ := h
  refine ⟨_, hr.comp polyAfterFrame, ?_⟩
  intro s a hs
  obtain ⟨bs, hb, hm⟩ := (KAnonymity.bitDecode_list_iff _ _).mp (e hs)
  dsimp only [Function.comp_apply]
  rw [hb]
  generalize f a = l at hm ⊢
  cases hm with
  | nil => rfl
  | cons _ ht =>
    rw [List.map_cons, List.flatten_cons, afterFrame_delimit]
    exact (KAnonymity.bitDecode_list_iff _ _).mpr ⟨_, rfl, ht⟩

private theorem checksIff {p q : α → Prop} (hp : Checks p) (hq : Checks q) :
    Checks (fun a => p a ↔ q a) := by
  simpa only [iff_iff_implies_and_implies] using (hp.imp hq).and (hq.imp hp)

private theorem checksListEq {f g : α → List β} (hf : Reads f) (hg : Reads g)
    (heq : Checks (fun z : α × β × β => z.2.1 = z.2.2)) : Checks (fun a => f a = g a) := by
  simpa only [List.forall₂_eq_eq_eq] using! BusRouting.Reads.zip hf hg (p := fun _ => Eq) heq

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

private theorem checkTest : Checks (fun a : Row × Cert => check a.1 a.2) := by
  unfold check valid step nextRow reach label
  repeat' first
    | apply Checks.and
    | apply Checks.or
    | apply checksIff
    | apply Checks.any
    | apply Checks.all
    | apply Checks.not
    | apply Checks.mem
    | apply Checks.lt
    | apply Checks.eq
    | apply checksListEq
    | exact Reads.self
    | apply Reads.fst
    | apply Reads.snd
    | apply readsTail
    | apply readsHead
    | exact Reads.const _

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

private def budget {R : Type} [Semiring R] (x : R) :=
  let n := x + 2
  let row := listSize n n
  let input := 3 * x
  let labels := listSize n (pairSize n input)
  let model := pairSize n (pairSize row labels)
  let trace := listSize n (pairSize input (listSize n row))
  pairSize model trace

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
  have row : (bitEncode M.2.1).length ≤ listSize (x.length + 2) (x.length + 2) :=
    list_bound (by omega) fun j hj => small j (hidx j hj)
  refine pair_bound (pair_bound (small _ (hidx _ ha.2.2.1))
    (pair_bound row (list_bound (hl.trans (by omega)) ?_))) (list_bound (by omega) ?_)
  · intro p hmem
    obtain ⟨hj, hsub⟩ := hlab p hmem
    exact pair_bound (small _ hj) ((length_bitEncode_sublist hsub).trans hin)
  · intro e he
    obtain ⟨hsub, hlen, hrows⟩ := hb e he
    simp only [List.length_nil, zero_add] at hlen
    exact pair_bound ((length_bitEncode_sublist hsub).trans hin) (list_bound (by omega) fun r hr =>
      (length_bitEncode_sublist (hrows r hr)).trans row)

end Helpers

/-- **LTL(F) SATISFIABILITY belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem ltlEventuallySatisfiability_mem_NP :
    ltlEventuallySatisfiabilityDec ∈ Cslib.Complexity.NP
    := by
  have hC : PolyDecodable Cert := by
    repeat' first | apply polyDecodable_prod | apply polyDecodable_list | exact polyDecodable_nat
  refine mem_NP_of_checks (good := fun i => WellFormed i ∧ LTLEventuallySatisfiabilityFeasible i)
    (polyDecodable_list polyDecodable_nat) hC (budget Polynomial.X) (fun x => ?_)
    checkTest (fun _ _ => sound) (fun x i hx h => ?_)
  · cases hx : bitDecode (α := Row) x <;> simp [ltlEventuallySatisfiabilityDec, hx]
  · obtain ⟨c, hc, hb⟩ := complete hx h.2
    exact ⟨c, hc, by simpa [budget, listSize, pairSize] using hb⟩

end MetaMathlibExt.Complexity.NPComplete.LTLEventuallySatisfiability

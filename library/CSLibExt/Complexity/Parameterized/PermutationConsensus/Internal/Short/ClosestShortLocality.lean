/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Short.ClosestLocalTrace
public import Mathlib.Order.Interval.Finset.Fin

/-! # Closest Short Locality -/

@[expose] public section

namespace Cslib.Complexity.PermutationConsensus.ClosestSearch

open Equiv Equiv.Perm Finset

/- A positional permutation equipped with a consecutive support of width at most three.
The locality argument applies to any trace with these witnesses. -/
structure ShortLocalMove (n : ℕ) where
  lo : Fin n
  hi : Fin n
  lo_le_hi : lo ≤ hi
  width : hi.val < lo.val + 3
  perm : Perm (Fin n)
  fixes : ∀ i ∉ Icc lo hi, perm i = i

namespace ShortLocalMove

variable {n : ℕ}

/- The interval designated as the support of a move. -/
def span (m : ShortLocalMove n) : Finset (Fin n) := Icc m.lo m.hi

lemma lo_mem_span (m : ShortLocalMove n) : m.lo ∈ m.span :=
  mem_Icc.mpr ⟨le_rfl, m.lo_le_hi⟩

lemma card_span_le (m : ShortLocalMove n) : m.span.card ≤ 3 := by
  rw [span, Fin.card_Icc]
  have h := m.width
  omega

end ShortLocalMove

namespace ShortLocalTrace

variable {n : ℕ}

/- The union of designated support intervals. -/
def touched : List (ShortLocalMove n) → Finset (Fin n)
  | [] => ∅
  | m :: ms => m.span ∪ touched ms

lemma mem_touched {ms : List (ShortLocalMove n)} {i : Fin n} :
    i ∈ touched ms ↔ ∃ m ∈ ms, i ∈ m.span := by
  induction ms with
  | nil => simp [touched]
  | cons m ms ih =>
    simp only [touched, mem_union, ih, List.mem_cons]
    constructor
    · rintro (hi | ⟨q, hq, hi⟩)
      · exact ⟨m, Or.inl rfl, hi⟩
      · exact ⟨q, Or.inr hq, hi⟩
    · rintro ⟨q, rfl | hq, hi⟩
      · exact Or.inl hi
      · exact Or.inr ⟨q, hq, hi⟩

lemma card_touched_le (ms : List (ShortLocalMove n)) : (touched ms).card ≤ 3 * ms.length := by
  induction ms with
  | nil => simp [touched]
  | cons m ms ih =>
    simp only [touched, List.length_cons]
    have h := card_union_le m.span (touched ms)
    have hm := m.card_span_le
    omega

/- Two positions are in the same consecutive component of `u` if the closed interval
between them is contained in `u`. -/
def Connected (u : Finset (Fin n)) (a b : Fin n) : Prop := Icc (min a b) (max a b) ⊆ u

instance (u : Finset (Fin n)) (a b : Fin n) : Decidable (Connected u a b) :=
  inferInstanceAs (Decidable (Icc (min a b) (max a b) ⊆ u))

private lemma mem_between {a b z : Fin n} (ha : a ≤ z) (hb : z ≤ b) :
    z ∈ Icc (min a b) (max a b) :=
  mem_Icc.mpr ⟨(min_le_left a b).trans ha, hb.trans (le_max_right a b)⟩

lemma connected_refl {u : Finset (Fin n)} {a : Fin n} (ha : a ∈ u) : Connected u a a := by
  intro z hz
  simp only [min_self, max_self, mem_Icc] at hz
  simpa only [le_antisymm hz.1 hz.2] using ha

lemma connected_symm {u : Finset (Fin n)} {a b : Fin n} (h : Connected u a b) :
    Connected u b a := by simpa only [Connected, min_comm, max_comm] using h

lemma connected_trans {u : Finset (Fin n)} {a b c : Fin n}
    (hab : Connected u a b) (hbc : Connected u b c) : Connected u a c := by
  intro z hz
  simp only [mem_Icc, min_le_iff, le_max_iff] at hz
  rcases le_total z b with hzb | hbz
  · rcases hz.1 with haz | hcz
    · exact hab (mem_between haz hzb)
    · exact (connected_symm hbc) (mem_between hcz hzb)
  · rcases hz.2 with hza | hzc
    · exact (connected_symm hab) (mem_between hbz hza)
    · exact hbc (mem_between hbz hzc)

lemma connected_left_mem {u : Finset (Fin n)} {a b : Fin n} (h : Connected u a b) : a ∈ u :=
  h (mem_Icc.mpr ⟨min_le_left a b, le_max_left a b⟩)

lemma connected_of_mem_span {ms : List (ShortLocalMove n)} {m : ShortLocalMove n}
    (hm : m ∈ ms) {a b : Fin n} (ha : a ∈ m.span) (hb : b ∈ m.span) :
    Connected (touched ms) a b := by
  rw [ShortLocalMove.span, mem_Icc] at ha hb
  intro z hz
  obtain ⟨hz₁, hz₂⟩ := mem_Icc.mp hz
  exact mem_touched.mpr ⟨m, hm,
    mem_Icc.mpr ⟨(le_min ha.1 hb.1).trans hz₁, hz₂.trans (max_le ha.2 hb.2)⟩⟩

/- Positional distance at most `k`, expressed with natural-number inequalities. -/
def Close (k : ℕ) (a b : Fin n) : Prop := a.val ≤ b.val + k ∧ b.val ≤ a.val + k

lemma close_weaken {k l : ℕ} {a b : Fin n} (h : Close k a b) (hkl : k ≤ l) : Close l a b := by
  unfold Close at *
  omega

lemma close_trans {k l : ℕ} {a b c : Fin n} (hab : Close k a b) (hbc : Close l b c) :
    Close (k + l) a c := by
  unfold Close at *
  omega

lemma connected_close {u : Finset (Fin n)} {a b : Fin n} (h : Connected u a b) :
    Close u.card a b := by
  rcases le_total a b with hab | hba
  · have hs : Icc a b ⊆ u := by
      simpa only [Connected, min_eq_left hab, max_eq_right hab] using h
    have hc := card_le_card hs
    rw [Fin.card_Icc] at hc
    change a.val ≤ b.val at hab
    unfold Close
    omega
  · have hs : Icc b a ⊆ u := by
      simpa only [Connected, min_eq_right hba, max_eq_left hba] using h
    have hc := card_le_card hs
    rw [Fin.card_Icc] at hc
    change b.val ≤ a.val at hba
    unfold Close
    omega

/- The union of consecutive components of `u` meeting `s`. -/
def selected (u s : Finset (Fin n)) : Finset (Fin n) :=
  u.filter fun i => ∃ j ∈ s, Connected u i j

lemma mem_selected {u s : Finset (Fin n)} {i : Fin n} :
    i ∈ selected u s ↔ ∃ j ∈ s, Connected u i j := by
  rw [selected, mem_filter]
  exact ⟨And.right, fun ⟨j, hj, h⟩ => ⟨connected_left_mem h, j, hj, h⟩⟩

lemma mem_selected_of_mem {u s : Finset (Fin n)} {i : Fin n} (hu : i ∈ u) (hs : i ∈ s) :
    i ∈ selected u s := mem_selected.mpr ⟨i, hs, connected_refl hu⟩

lemma mem_selected_iff_of_mem_span {ms : List (ShortLocalMove n)} {m : ShortLocalMove n}
    (hm : m ∈ ms) (s : Finset (Fin n)) {i : Fin n} (hi : i ∈ m.span) :
    i ∈ selected (touched ms) s ↔ m.lo ∈ selected (touched ms) s := by
  have hconn := connected_of_mem_span hm hi m.lo_mem_span
  simp only [mem_selected]
  exact ⟨fun ⟨j, hj, h⟩ => ⟨j, hj, connected_trans (connected_symm hconn) h⟩,
    fun ⟨j, hj, h⟩ => ⟨j, hj, connected_trans hconn h⟩⟩

lemma selected_close (ms : List (ShortLocalMove n)) (s : Finset (Fin n)) {i : Fin n}
    (hi : i ∈ selected (touched ms) s) : ∃ j ∈ s, Close (3 * ms.length) i j := by
  obtain ⟨j, hj, hij⟩ := mem_selected.mp hi
  exact ⟨j, hj, close_weaken (connected_close hij) (card_touched_le ms)⟩

/- The chronological action of a trace; words are acted on by right composition. -/
def act (ms : List (ShortLocalMove n)) : Perm (Fin n) := (ms.map ShortLocalMove.perm).prod

@[simp] lemma act_nil : act ([] : List (ShortLocalMove n)) = 1 := rfl

@[simp] lemma act_cons (m : ShortLocalMove n) (ms : List (ShortLocalMove n)) :
    act (m :: ms) = m.perm * act ms := rfl

lemma act_fixes_if_not_touched (ms : List (ShortLocalMove n)) {i : Fin n}
    (hi : i ∉ touched ms) : act ms i = i := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    have hs : i ∉ m.span := fun h => hi (mem_union_left _ h)
    have ht : i ∉ touched ms := fun h => hi (mem_union_right _ h)
    rw [act_cons, mul_apply, ih ht, m.fixes _ hs]

/- Keep exactly the moves in components meeting the seed set. -/
def retain (ms : List (ShortLocalMove n)) (s : Finset (Fin n)) : List (ShortLocalMove n) :=
  ms.filter fun m => decide (m.lo ∈ selected (touched ms) s)

lemma mem_retain {ms : List (ShortLocalMove n)} {s : Finset (Fin n)} {m : ShortLocalMove n} :
    m ∈ retain ms s ↔ m ∈ ms ∧ m.lo ∈ selected (touched ms) s := by simp [retain]

lemma retain_length_le (ms : List (ShortLocalMove n)) (s : Finset (Fin n)) :
    (retain ms s).length ≤ ms.length := List.length_filter_le ..

lemma retained_span_close {ms : List (ShortLocalMove n)} {s : Finset (Fin n)}
    {m : ShortLocalMove n} (hm : m ∈ retain ms s) {i : Fin n} (hi : i ∈ m.span) :
    ∃ j ∈ s, Close (3 * ms.length) i j := by
  obtain ⟨hm, hlo⟩ := mem_retain.mp hm
  exact selected_close ms s ((mem_selected_iff_of_mem_span hm s hi).mpr hlo)

private lemma maps_into_of_fixes_complement {α : Type*} (p : Perm α) (s : Set α)
    (h : ∀ i ∉ s, p i = i) {i : α} (hi : i ∈ s) : p i ∈ s := by
  by_contra hp
  have he : p i = i := p.injective (h (p i) hp)
  exact hp (he.symm ▸ hi)

private lemma act_filter (ms : List (ShortLocalMove n)) (s : Set (Fin n))
    (keep : ShortLocalMove n → Bool)
    (hin : ∀ m ∈ ms, keep m = false → ∀ i ∈ s, m.perm i = i)
    (hout : ∀ m ∈ ms, keep m = true → ∀ i ∉ s, m.perm i = i) :
    (∀ i ∈ s, act (ms.filter keep) i = act ms i) ∧
      (∀ i ∉ s, act (ms.filter keep) i = i) := by
  have preserves (qs : List (ShortLocalMove n)) (hq : ∀ m ∈ qs, ∀ i ∈ s, m.perm i ∈ s) :
      ∀ i ∈ s, act qs i ∈ s := by
    induction qs with
    | nil => exact fun _ hi => hi
    | cons m qs ih =>
      intro i hi
      exact hq m List.mem_cons_self _ (ih (fun q h => hq q (List.mem_cons_of_mem _ h)) i hi)
  induction ms with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  | cons m ms ih =>
    obtain ⟨hi, ho⟩ := ih (fun q h => hin q (List.mem_cons_of_mem _ h))
      (fun q h => hout q (List.mem_cons_of_mem _ h))
    cases h : keep m with
    | true =>
      simp only [List.filter_cons, h, ite_true, act_cons, mul_apply]
      exact ⟨fun i hi' => congrArg m.perm (hi i hi'), fun i ho' =>
        (congrArg m.perm (ho i ho')).trans (hout m List.mem_cons_self h i ho')⟩
    | false =>
      simp only [List.filter_cons, h, Bool.false_eq_true, ite_false, act_cons, mul_apply]
      refine ⟨fun i hi' => (hi i hi').trans ?_, ho⟩
      have hpres (q : ShortLocalMove n) (hq : q ∈ ms) (j : Fin n) (hj : j ∈ s) : q.perm j ∈ s := by
        have hq' := List.mem_cons_of_mem m hq
        cases he : keep q with
        | false => rw [hin q hq' he j hj]; exact hj
        | true => exact maps_into_of_fixes_complement _ s (hout q hq' he) hj
      exact (hin m List.mem_cons_self h _ (preserves ms hpres i hi')).symm

/- Deletion leaves the trace action unchanged on selected components and fixes their complement. -/
lemma act_retain (ms : List (ShortLocalMove n)) (s : Finset (Fin n)) :
    (∀ i ∈ selected (touched ms) s, act (retain ms s) i = act ms i) ∧
      (∀ i ∉ selected (touched ms) s, act (retain ms s) i = i) := by
  change (∀ i ∈ (↑(selected (touched ms) s) : Set (Fin n)), act (retain ms s) i = act ms i) ∧
    (∀ i ∉ (↑(selected (touched ms) s) : Set (Fin n)), act (retain ms s) i = i)
  unfold retain
  apply act_filter
  · intro m hm h i hi
    apply m.fixes
    intro his
    have hlo := (mem_selected_iff_of_mem_span hm s his).mp hi
    simp [hlo] at h
  · intro m hm h i hi
    apply m.fixes
    intro his
    exact hi ((mem_selected_iff_of_mem_span hm s his).mpr (of_decide_eq_true h))

end ShortLocalTrace
end Cslib.Complexity.PermutationConsensus.ClosestSearch

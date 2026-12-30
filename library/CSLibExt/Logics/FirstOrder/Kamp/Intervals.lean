/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.FirstOrder.Kamp.Profiles

/-!
# Matching marked positions

The marks are ordered pairs, one coordinate per word. Inserting a position in one word
splits a single interval, unless a variable already marks that position.
-/

@[expose] public section

namespace Cslib.LTL.Word.Kamp

variable {A : Type} {w v : ωSequence A} {r i j k l : ℕ} {ps : List (ℕ × ℕ)}

/-- The paired marks in the suffixes starting at `i` and `j` occur in strict order in each
word, carry equal letters, and separate gaps of equal rank `r` profile, including both ends. -/
inductive Aligned (w v : ωSequence A) (r : ℕ) : ℕ → ℕ → List (ℕ × ℕ) → Prop
  | nil {i j : ℕ} : suffix w r i = suffix v r j → Aligned w v r i j []
  | cons {i j k l : ℕ} {ps : List (ℕ × ℕ)} : i ≤ k → j ≤ l →
      profile r (w.extract i k) = profile r (v.extract j l) → w k = v l →
      Aligned w v r (k + 1) (l + 1) ps → Aligned w v r i j ((k, l) :: ps)

lemma Aligned.swap (h : Aligned w v r i j ps) : Aligned v w r j i (ps.map Prod.swap) := by
  induction h with
  | nil e => exact .nil e.symm
  | cons a b e h _ ih => exact .cons b a e.symm h.symm ih

lemma Aligned.lower (h : Aligned w v (r + 1) i j ps) : Aligned w v r i j ps := by
  induction h with
  | nil e => exact .nil (congrArg Prod.fst e)
  | cons a b e h _ ih => exact .cons a b (congrArg Prod.fst e) h ih

private lemma Aligned.bounds (h : Aligned w v r i j ps) (p : (k, l) ∈ ps) :
    i ≤ k ∧ j ≤ l ∧ w k = v l := by
  induction h with
  | nil => simp at p
  | cons a b _ e _ ih =>
    rcases List.mem_cons.mp p with h | h
    · cases h; exact ⟨a, b, e⟩
    · obtain ⟨u, v, he⟩ := ih h
      exact ⟨by omega, by omega, he⟩

lemma Aligned.compare (h : Aligned w v r i j ps) {a b : ℕ} (p : (k, l) ∈ ps)
    (q : (a, b) ∈ ps) : (k < a ↔ l < b) ∧ (k = a ↔ l = b) ∧ w k = v l := by
  induction h with
  | nil => simp at p
  | cons _ _ _ e t ih =>
    rcases List.mem_cons.mp p with hp | hp <;> rcases List.mem_cons.mp q with hq | hq
    · cases hp; cases hq; simp [e]
    · cases hp
      obtain ⟨u, v, _⟩ := t.bounds hq
      exact ⟨by omega, by omega, e⟩
    · cases hq
      obtain ⟨u, v, he⟩ := t.bounds hp
      exact ⟨by omega, by omega, he⟩
    · exact ih hp hq

private lemma match_gap (h : profile (r + 1) (w.extract i k) = profile (r + 1) (v.extract j l))
    {x : ℕ} (hi : i ≤ x) (hk : x < k) : ∃ y, j ≤ y ∧ y < l ∧
      profile r (w.extract i x) = profile r (v.extract j y) ∧ w x = v y ∧
      profile r (w.extract (x + 1) k) = profile r (v.extract (y + 1) l) := by
  have split {u : ωSequence A} {a b c : ℕ} (hab : a ≤ b) (hbc : b < c) :
      u.extract a c = u.extract a b ++ u b :: u.extract (b + 1) c := by
    rw [← ωSequence.append_extract_extract (show a ≤ b + 1 by omega) hbc,
      ωSequence.extract_succ_right hab, List.append_assoc, List.singleton_append]
  have hm : (profile r (w.extract i x), w x, profile r (w.extract (x + 1) k)) ∈
      (profile (r + 1) (v.extract j l)).2 := by
    rw [← h]
    exact ⟨_, _, split hi hk, rfl, rfl⟩
  obtain ⟨u, s, e, hu, hs⟩ := hm
  let y := j + u.length
  have hn := congrArg List.length e
  simp only [ωSequence.length_extract, List.length_append, List.length_cons] at hn
  have hj : j ≤ y := by unfold y; omega
  have hl : y < l := by unfold y; omega
  obtain ⟨he, ht⟩ := List.append_inj ((split (u := v) hj hl).symm.trans e)
    (by rw [ωSequence.length_extract]; unfold y; omega)
  obtain ⟨ha, hb⟩ := List.cons.inj ht
  exact ⟨y, hj, hl, hu.symm.trans (congrArg _ he.symm), ha.symm,
    hs.symm.trans (congrArg _ hb.symm)⟩

lemma Aligned.insert (h : Aligned w v (r + 1) i j ps) {x : ℕ} (hx : i ≤ x) :
    ∃ y qs, Aligned w v r i j qs ∧ (x, y) ∈ qs ∧ ps ⊆ qs := by
  induction h with
  | @nil i j e =>
    have hm : (profile r (w.extract i x), w x, suffix w r (x + 1)) ∈
        (suffix v (r + 1) j).2 := by
      rw [← e]
      exact ⟨x, hx, rfl, rfl, rfl⟩
    obtain ⟨y, hy, hl, ha, hr⟩ := hm
    exact ⟨y, [(x, y)], .cons hx hy hl.symm ha.symm (.nil hr.symm), by simp, by simp⟩
  | @cons i j k l ps a b e t tail ih =>
    rcases lt_trichotomy x k with hk | rfl | hk
    · obtain ⟨y, hy, hyl, hl, ha, hr⟩ := match_gap e hx hk
      exact ⟨y, _, .cons hx hy hl ha (.cons hk hyl hr t tail.lower),
        List.mem_cons_self, List.subset_cons_of_subset _ (List.Subset.refl _)⟩
    · exact ⟨l, _, .cons a b (congrArg Prod.fst e) t tail.lower,
        List.mem_cons_self, List.Subset.refl _⟩
    · obtain ⟨y, qs, h, p, sub⟩ := ih hk
      exact ⟨y, _, .cons a b (congrArg Prod.fst e) t h,
        List.mem_cons_of_mem _ p, List.cons_subset_cons _ sub⟩

end Cslib.LTL.Word.Kamp

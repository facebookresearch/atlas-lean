/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.UnitLengthTreeGridEmbeddingHardness.Rigid

/-!
# Reading a satisfying assignment from the upper arms
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UnitLengthTreeGridEmbedding.Comb

open Vertex

namespace Drawing

variable {t : Table} (d : Drawing t) (h : d.Level) {i j : ℕ} (hi : i < t.cols)
  {b : Bool} (hb : d.pos (tooth (station i) b) = ((station i : ℤ), 1)) (hj : j < t.m)

include h hi hb hj in
private theorem sides (s : Bool) :
    d.pos (leaf i b (j + 1) s) = ((station i : ℤ) + 1, (j : ℤ) + 3) ∨
    d.pos (leaf i b (j + 1) s) = ((station i : ℤ) - 1, (j : ℤ) + 3) := by
  have he := d.leaf_step hi b (r := j + 1) (by omega) s
  rw [d.rod h hi hb _ (by omega)] at he
  have hn (r : ℕ) (hr : r < t.m + 2) :
      d.pos (leaf i b (j + 1) s) ≠ ((station i : ℤ), (r : ℤ) + 2) := by
    rw [← d.rod h hi hb r hr]
    intro e
    cases d.inj (u := leaf i b (j + 1) s) (v := hub i b r) ⟨hi, by omega⟩ ⟨hi, by omega⟩ e
  have ha := hn j (by omega)
  have hc := hn (j + 2) (by omega)
  simp only [ne_eq, Prod.ext_iff, Step] at ha hc he ⊢
  omega

include h hi hb hj in
private theorem outward {s : Bool} (hs : t.active i b j s = true) (k : ℤ)
    (hk : k = 1 ∨ k = -1)
    (hp : d.pos (leaf i b (j + 1) s) = ((station i : ℤ) + k, (j : ℤ) + 3)) :
    d.pos (flag i b j s) = ((station i : ℤ) + 2 * k, (j : ℤ) + 3) := by
  have hv : t.Valid (flag i b j s) := ⟨hi, hj⟩
  have he := d.step hv (by simp)
  simp only [Table.parent, hs, ite_true, hp] at he
  have avoid (r : ℕ) (hr : r < t.m + 2) :
      ¬ Step ((station i : ℤ), (r : ℤ) + 2) (d.pos (flag i b j s)) := by
    rw [← d.rod h hi hb r hr]
    intro ha
    obtain ⟨v, hm, hh, e⟩ := d.hub_full hi b hr _ ha
    have eq := d.inj hh hv e
    subst v
    cases r <;> simp [Table.parent] at hm
  have hn : d.pos (flag i b j s) ≠ ((station i : ℤ), ((j + 1 : ℕ) : ℤ) + 2) := by
    rw [← d.rod h hi hb (j + 1) (by omega)]
    intro e
    cases d.inj hv (v := hub i b (j + 1)) ⟨hi, by omega⟩ e
  have ha := avoid j (by omega)
  have hc := avoid (j + 2) (by omega)
  simp only [Step, ne_eq, Prod.ext_iff] at he hn ha hc ⊢
  have hh : (d.pos (flag i b j s)).2 = (j : ℤ) + 3 := by
    by_contra hn'
    by_cases hlt : (d.pos (flag i b j s)).2 < (j : ℤ) + 3
    · apply ha; omega
    · apply hc; omega
  omega

include h hi hb hj in
private theorem guard (hg : i = 0 ∨ i = t.n + 2) (k : ℤ) (hk : k = 1 ∨ k = -1) :
    ∃ s, d.pos (flag i b j s) = ((station i : ℤ) + 2 * k, (j : ℤ) + 3) := by
  have ha : ∀ s, t.active i b j s = true := by
    intro s
    rcases hg with rfl | rfl <;> simp [Table.active]
  suffices ∃ s, d.pos (leaf i b (j + 1) s) = ((station i : ℤ) + k, (j : ℤ) + 3) by
    obtain ⟨s, hs⟩ := this
    exact ⟨s, d.outward h hi hb hj (ha s) k hk hs⟩
  have hn : d.pos (leaf i b (j + 1) false) ≠ d.pos (leaf i b (j + 1) true) := by
    intro e
    cases d.inj (u := leaf i b (j + 1) false) (v := leaf i b (j + 1) true)
      ⟨hi, by omega⟩ ⟨hi, by omega⟩ e
  have hf := d.sides h hi hb hj false
  have ht := d.sides h hi hb hj true
  by_cases he : d.pos (leaf i b (j + 1) false) = ((station i : ℤ) + k, (j : ℤ) + 3)
  · exact ⟨false, he⟩
  refine ⟨true, ?_⟩
  simp only [ne_eq, Prod.ext_iff] at hn hf ht he ⊢
  omega

include h hj in
private theorem row (a : ℕ → Bool)
    (ha : ∀ i < t.cols, d.pos (tooth (station i) (a i)) = ((station i : ℤ), 1)) :
    ∃ i, 0 < i ∧ i < t.n + 2 ∧ t.hit i (a i) j = true := by
  by_contra! hn
  have push (k : ℕ) (hk : k < t.n + 2) :
      ∃ s, d.pos (flag k (a k) j s) = ((station k : ℤ) + 2, (j : ℤ) + 3) := by
    induction k with
    | zero =>
      have hz : 0 < t.cols := by unfold Table.cols; omega
      simpa using d.guard h hz (ha 0 hz) hj (.inl rfl) 1 (.inl rfl)
    | succ k ih =>
      have h₁ : k < t.cols := by unfold Table.cols; omega
      have h₂ : k + 1 < t.cols := by unfold Table.cols; omega
      have hm := hn (k + 1) (by omega) hk
      have he : t.active (k + 1) (a (k + 1)) j false = true := by
        simp [Table.active, hm]
      rcases d.sides h h₂ (ha _ h₂) hj false with hr | hl
      · refine ⟨false, ?_⟩
        simpa using d.outward h h₂ (ha _ h₂) hj he 1 (.inl rfl) hr
      · obtain ⟨s, hs⟩ := ih (by omega)
        have hp := d.outward h h₂ (ha _ h₂) hj he (-1) (.inr rfl)
          (by simpa [sub_eq_add_neg] using hl)
        have eq := d.inj (u := flag k (a k) j s) (v := flag (k + 1) (a (k + 1)) j false)
          ⟨h₁, hj⟩ ⟨h₂, hj⟩ (by rw [hs, hp]; refine Prod.ext ?_ rfl; dsimp [station]; omega)
        simp at eq
  have hg : t.n + 2 < t.cols := by unfold Table.cols; omega
  obtain ⟨s, hs⟩ := push (t.n + 1) (by omega)
  obtain ⟨r, hr⟩ := d.guard h hg (ha _ hg) hj (.inr rfl) (-1) (.inr rfl)
  have eq := d.inj (u := flag (t.n + 1) (a (t.n + 1)) j s)
    (v := flag (t.n + 2) (a (t.n + 2)) j r) ⟨by unfold Table.cols; omega, hj⟩ ⟨hg, hj⟩
    (by rw [hs, hr]; refine Prod.ext ?_ rfl; dsimp [station]; omega)
  simp at eq

include d in
/-- Any drawing gives one satisfying choice of polarities for all rows. -/
theorem sat : t.Sat := by
  classical
  obtain ⟨e, hl, hd⟩ := d.orient
  have h : ∀ i, ∃ b, i < t.cols →
      e.pos (tooth (station i) b) = ((station i : ℤ), 1) := by
    intro i
    by_cases hi : i < t.cols
    · obtain ⟨b, hb⟩ := e.upper hl hi
      exact ⟨b, fun _ => hb⟩
    · exact ⟨false, fun h => (hi h).elim⟩
  choose a ha using h
  have hx : station (t.n + 1) < t.width := by
    unfold station Table.width Table.start Table.cols
    omega
  have he := e.inj (u := tooth (station (t.n + 1)) (a (t.n + 1)))
    (v := tooth (station (t.n + 1)) false) hx hx
    ((ha _ (by unfold Table.cols; omega)).trans hd.symm)
  have hdummy := (tooth.inj he).2
  refine ⟨fun i => a (i + 1), ?_⟩
  intro j hj
  obtain ⟨i, hi, hu, hh⟩ := e.row hl hj a ha
  have hne : i ≠ t.n + 1 := by
    intro eq
    subst i
    simp [Table.hit, hdummy] at hh
  refine ⟨i - 1, by omega, ?_⟩
  simpa [Table.hit, Nat.ne_of_gt hi, Nat.ne_of_lt hu, hne, Nat.sub_add_cancel hi] using hh

end Drawing
end MetaMathlibExt.Complexity.NPComplete.UnitLengthTreeGridEmbedding.Comb

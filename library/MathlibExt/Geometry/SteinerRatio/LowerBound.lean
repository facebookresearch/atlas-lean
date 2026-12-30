/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SteinerRatio.Pruning
import Mathlib.Tactic.Linarith

/-!
# Lower bound for the planar Steiner ratio

Grow a rooted branch, minimize and descend to the first fork with three or four
tips below it and at most two below each child. Prune there and apply induction
on the terminal set. Comparing with arbitrary trees on supersets gives the
bound for the infimum of their lengths.
The catalogue description and theorem docstring below are retained from the
original proof request. The final sentence of the docstring describes that request.
-/

@[expose] public section

namespace MathlibExt.Geometry.SteinerRatio

variable {V : Finset Plane} {L : ℝ} {p q x y z : Plane} {a b c : Branch}

private theorem three_tips (h : Hub V L p (.tip x) (.tip y) (.tip z))
    (hl : Lower V L) (ih : Smaller V) (hy : ‖p - x‖ ≤ ‖p - y‖) (hz : ‖p - x‖ ≤ ‖p - z‖) :
    Paid V L := by
  by_contra bad
  have hg : Fork (bearing p x) (bearing p y) (bearing p z) :=
    h.directions hl (h.nonterminal ih bad)
  have hc := hg.two_chords (norm_nonneg _) hy hz
  rw [bearing_scale, bearing_scale, bearing_scale, sub_sub_sub_cancel_right,
    sub_sub_sub_cancel_right] at hc
  have hv : V = {x, y, z} := by rw [h.parts]; ext; simp [Branch.leaves]; tauto
  apply bad
  rw [hv]
  refine ⟨[(x, y), (x, z)], ?_, by simp [Internal], ?_⟩
  · intro P hP u hu v hv
    obtain ⟨he, hf, _⟩ := stable_cons.mp hP |>.imp_right stable_cons.mp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> tauto
  · simpa [h.cost] using hc

private theorem star (h : Hub V L p (.tip x) (.tip y) (.tip z))
    (hl : Lower V L) (ih : Smaller V) : Paid V L := by
  rcases le_total ‖p - x‖ ‖p - y‖ with h₁ | h₁
  · rcases le_total ‖p - x‖ ‖p - z‖ with h₂ | h₂
    · exact three_tips h hl ih h₁ h₂
    · exact three_tips h.rotate.rotate hl ih h₂ (h₂.trans h₁)
  · rcases le_total ‖p - y‖ ‖p - z‖ with h₂ | h₂
    · exact three_tips h.swap hl ih h₁ h₂
    · exact three_tips h.rotate.rotate hl ih (h₂.trans h₁) h₂

private theorem branch_cases (a : Branch) :
    (∃ x, a = .tip x) ∨ ∃ p s t, a = .fork p s t := by
  cases a with
  | tip x => exact Or.inl ⟨x, rfl⟩
  | fork p s t => exact Or.inr ⟨p, s, t, rfl⟩

private theorem one_tip (ha : a.Clean) (hc : a.leaves.card ≤ 1) : ∃ x, a = .tip x := by
  rcases branch_cases a with h | ⟨p, s, t, rfl⟩
  · exact h
  · rw [Branch.leaves, Finset.card_union_of_disjoint ha.2.2] at hc
    have := Finset.card_pos.mpr s.leaves_nonempty
    have := Finset.card_pos.mpr t.leaves_nonempty
    omega

private theorem small_branch (ha : a.Clean) (hc : a.leaves.card ≤ 2) :
    (∃ x, a = .tip x) ∨ ∃ p x y, a = .fork p (.tip x) (.tip y) := by
  rcases branch_cases a with h | ⟨p, s, t, rfl⟩
  · exact Or.inl h
  · rw [Branch.leaves, Finset.card_union_of_disjoint ha.2.2] at hc
    have := Finset.card_pos.mpr s.leaves_nonempty
    have := Finset.card_pos.mpr t.leaves_nonempty
    obtain ⟨x, hx⟩ := one_tip ha.1 (by omega)
    obtain ⟨y, hy⟩ := one_tip ha.2.1 (by omega)
    exact Or.inr ⟨p, x, y, by rw [hx, hy]⟩

private theorem descend (hl : Lower V L) (ih : Smaller V) (h : Hub V L p a b c)
    (n : ℕ) (hn : a.leaves.card + b.leaves.card ≤ n)
    (hb : 3 ≤ a.leaves.card + b.leaves.card) : Paid V L := by
  induction n generalizing p a b c with
  | zero => omega
  | succ n step =>
    by_cases ha : 3 ≤ a.leaves.card
    · rcases branch_cases a with ⟨x, rfl⟩ | ⟨q, s, t, rfl⟩
      · simp [Branch.leaves] at ha
      · rw [Branch.leaves, Finset.card_union_of_disjoint h.first.2.2] at ha hn
        have := Finset.card_pos.mpr b.leaves_nonempty
        exact step h.reroot (by omega) ha
    by_cases hc : 3 ≤ b.leaves.card
    · rcases branch_cases b with ⟨x, rfl⟩ | ⟨q, s, t, rfl⟩
      · simp [Branch.leaves] at hc
      · rw [Branch.leaves, Finset.card_union_of_disjoint h.second.2.2] at hc hn
        have := Finset.card_pos.mpr a.leaves_nonempty
        exact step h.rotate.reroot (by omega) hc
    rcases small_branch h.first (by omega) with ⟨x, rfl⟩ | ⟨q, x, y, rfl⟩ <;>
      rcases small_branch h.second (by omega) with ⟨z, rfl⟩ | ⟨r, u, v, rfl⟩
    · simp [Branch.leaves] at hb
    · exact h.swap.prune_three hl ih
    · exact h.prune_three hl ih
    · exact h.prune_four hl ih

private theorem from_root (ih : Smaller V) (hp : p ∈ V)
    (h : Branch.Best (V.erase p) p a) (hl : Lower V (a.cost p)) : Paid V (a.cost p) := by
  have hv : V = insert p a.leaves := by rw [h.2.1, Finset.insert_erase hp]
  have hn : p ∉ a.leaves := by simp [h.2.1]
  cases a with
  | tip x =>
    rw [hv, Branch.leaves, Branch.cost_tip]
    refine ⟨[(p, x)], ?_, by simp [Internal], ?_⟩
    · intro P he y hy z hz
      have heq : P p ↔ P x := he _ List.mem_cons_self
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy hz
      rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;> tauto
    · simp
      linarith [norm_nonneg (p - x)]
  | fork q s t =>
    rw [Branch.leaves, Finset.mem_union, not_or] at hn
    have g : Hub V ((Branch.fork q s t).cost p) q s t (.tip p) := by
      refine ⟨h.1.1, h.1.2.1, trivial, h.1.2.2, ?_, ?_, ?_, ?_⟩
      · simpa [Branch.leaves] using hn.1
      · simpa [Branch.leaves] using hn.2
      · rw [hv]; ext; simp [Branch.leaves]
      · rw [Branch.cost_fork, Branch.cost_tip, norm_sub_rev, add_comm]
    by_cases hb : 3 ≤ s.leaves.card + t.leaves.card
    · exact descend hl ih g _ le_rfl hb
    have := Finset.card_pos.mpr s.leaves_nonempty
    have := Finset.card_pos.mpr t.leaves_nonempty
    obtain ⟨x, rfl⟩ := one_tip g.first (by omega)
    obtain ⟨y, rfl⟩ := one_tip g.second (by omega)
    exact star g hl ih

/-- Every finite terminal set spanned by a list of planar links admits a
terminal-only network of length at most 125/103 times the length of the list. -/
theorem paid_of_spans {es : Links} (hs : Spans es V) : Paid V (linkCost es) := by
  induction V using Finset.strongInductionOn generalizing es with
  | _ V ih =>
    by_cases h : 1 < V.card
    · obtain ⟨p, hp, q, hq, hne⟩ := Finset.one_lt_card.mp h
      have hn : (V.erase p).Nonempty := ⟨q, Finset.mem_erase.mpr ⟨hne.symm, hq⟩⟩
      obtain ⟨a, ha⟩ := Branch.exists_best _ hn p
      have hl : Lower V (a.cost p) := by
        intro s h'
        obtain ⟨b, hb, he, hc⟩ := Branch.of_spans h' hp hn (Finset.erase_subset p V)
        exact (ha.2.2 b hb he).trans hc
      exact (from_root (fun U hu _ => ih U hu) hp ha hl).mono (hl es hs)
    · refine ⟨[], ?_, by simp [Internal], ?_⟩
      · intro P _ x hx y hy
        rw [Finset.card_le_one.mp (le_of_not_gt h) x hx y hy]
      · rw [linkCost_nil, mul_zero]
        exact mul_nonneg (by norm_num) (linkCost_nonneg _)

/-- For at least two distinct terminals, the ratio of the two infimum lengths
is at least 824/1000. -/
theorem ratio_lower (hv : 2 ≤ V.card) :
    (824 / 1000 : ℝ) ≤ steinerLength V / mstLength V := by
  rw [le_div_iff₀ (mst_pos hv)]
  have hn : V.Nonempty := Finset.card_pos.mp (by omega)
  apply le_csInf (steinerTreeLengths_nonempty hn)
  rintro _ ⟨W, hsub, G, hG, rfl⟩
  obtain ⟨s, hs, hc⟩ := links_of_tree hG
  have h : Spans s V := fun P hp x hx y hy => hs P hp x (hsub hx) y (hsub hy)
  obtain ⟨es, he, hi, hb⟩ := paid_of_spans h
  linarith [mst_le_links hn he hi]

end MathlibExt.Geometry.SteinerRatio

namespace MathlibExt.Geometry.SteinerRatioWanted

open MathlibExt.Geometry.SteinerRatio

/-!
# Catalogue bounds for the Steiner ratio

The classical published bounds from Optimization Problems record 43a,
as proof requests against `steinerRatioConstant`. The stronger 2026
catalogue rows (`0.8559`, and `0.860` asterisked) are computer-assisted
and conditional on the KHSHGW2026 lemma layer, so they are recorded in
the Sources entry and omitted here. The Gilbert--Pollak conjecture
(`GilbertPollakConjecture`) remains open and is not asserted.
-/

/-- **Chung–Graham lower bound for the Steiner ratio.** The Steiner ratio constant, the infimum
over finite sets $V$ of at least two points in the Euclidean plane of the length of a Steiner
minimal tree for $V$ divided by the length of a minimum spanning tree of $V$, is at least $0.824$.

Source: Chung and Graham (1985), via the frozen catalogue's best
unconditional published lower bound `0.824` before the conditional 2026
computer-assisted rows. Known literature result; its proof is not
supplied here. -/
theorem chungGrahamLowerBound_wanted :
    (824 / 1000 : ℝ) ≤ steinerRatioConstant := by
  apply le_csInf
  · obtain ⟨V, hv⟩ := Infinite.exists_subset_card_eq Plane 2
    exact ⟨_, V, hv.ge, rfl⟩
  · rintro _ ⟨V, hv, rfl⟩
    exact ratio_lower hv

end MathlibExt.Geometry.SteinerRatioWanted

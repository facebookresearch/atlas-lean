/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.WellFoundedSet

/-!
# Well-quasi-ordering the nodes of a labelled forest

Consider a forest whose nodes carry bounded natural-number labels, with a preorder on its nodes that
partially well-orders the leaves. It partially well-orders all nodes if every node lies above those
of its descendants that carry the same label and are reached through nodes with labels at least as
large, and if every sequence of nodes whose children are partially well-ordered has two terms in
ascending order.

## Main results

* `Set.PartiallyWellOrderedOn.of_labelled_forest`: the statement above, for a set `S` of nodes and
  a partially well-ordered set `L` that together contain all children of the nodes in `S`.

## References

* C. St. J. A. Nash-Williams, *On well-quasi-ordering finite trees*, Proc. Cambridge Philos. Soc.
  59 (1963) 833–835 (not read; unverified).
* N. Robertson, P. D. Seymour, *Graph minors. IV. Tree-width and well-quasi-ordering*, J. Combin.
  Theory Ser. B 48 (1990) 227–254 (not read; unverified).
-/

public section

namespace Set.PartiallyWellOrderedOn

open Relation

/-- **Well-quasi-ordering the nodes of a labelled forest.** Let `r` be a preorder on `α`, let
`child` be a relation along which the rank `rk` strictly decreases, and let `φ` label the elements
of `α` by natural numbers. Let `L` be partially well-ordered by `r`, and let `S` be a set whose
elements have labels in `[b, b + n)` and all their children in `S ∪ L`. Suppose that

* if `f` is reached from `e ∈ S` by repeatedly passing to a child, `f` and `e` have the same label
  and every node passed has at least that label, then `r f e`;
* every sequence in `S` whose terms' children form a partially well-ordered set has two terms
  `s i`, `s j` with `i < j` and `r (s i) (s j)`.

Then `S ∪ L` is partially well-ordered by `r`. -/
theorem of_labelled_forest {α : Type*} {r : α → α → Prop} [IsPreorder α r]
    {child : α → α → Prop} {rk : α → ℕ} (hrk : ∀ c e, child c e → rk c < rk e) {φ : α → ℕ}
    (n b : ℕ) {S L : Set α} (hL : L.PartiallyWellOrderedOn r)
    (hS : ∀ e ∈ S, ∀ c, child c e → c ∈ S ∪ L) (hφ : ∀ e ∈ S, b ≤ φ e ∧ φ e < b + n)
    (hlink : ∀ e ∈ S, ∀ f, φ f = φ e →
      ReflTransGen (fun c d ↦ child c d ∧ φ e ≤ φ c) f e → r f e)
    (hstep : ∀ s : ℕ → α, (∀ i, s i ∈ S) →
      {c | ∃ i, child c (s i)}.PartiallyWellOrderedOn r → ∃ i j, i < j ∧ r (s i) (s j)) :
    (S ∪ L).PartiallyWellOrderedOn r := by
  induction n generalizing b S L with
  | zero =>
    have : S = ∅ := eq_empty_of_forall_notMem fun e he ↦ by have := hφ e he; omega
    simpa [this] using hL
  | succ n ih =>
    -- The nodes of smallest label are partially well-ordered.
    have h₀ : {e ∈ S | φ e = b}.PartiallyWellOrderedOn r := by
      rw [iff_not_exists_isMinBadSeq rk]
      rintro ⟨g, hg, hmin⟩
      let R : α → α → Prop := fun c d ↦ child c d ∧ c ∈ S
      have hR : ∀ {f e}, TransGen R f e → rk f < rk e := fun h ↦ by
        induction h with
        | single h => exact hrk _ _ h.1
        | tail _ h ih => exact ih.trans (hrk _ _ h.1)
      have hRr : ∀ {f i}, φ f = b → TransGen R f (g i) → r f (g i) := fun {f i} hf h ↦
        hlink _ (hg.1 i).1 _ (hf.trans (hg.1 i).2.symm)
          (ReflTransGen.mono (fun c d hcd ↦
            ⟨hcd.1, (hg.1 i).2.le.trans (hφ c hcd.2).1⟩) _ _ h.to_reflTransGen)
      let D : Set α := {f | (f ∈ S ∧ φ f = b) ∧ ∃ i, TransGen R f (g i)}
      have hD : D.PartiallyWellOrderedOn r := by
        rw [iff_forall_not_isBadSeq]
        intro h hh
        choose idx hidx using fun j ↦ (hh.1 j).2
        obtain ⟨j₀, hj₀⟩ : ∃ j₀, ∀ j, idx j₀ ≤ idx j :=
          ⟨Function.argmin idx, fun j ↦ Function.argmin_le idx j⟩
        refine hmin (idx j₀) (fun m ↦ if m < idx j₀ then g m else h (j₀ + (m - idx j₀)))
          (fun m hm ↦ (ite_eq_left hm).symm) (by simpa using hR (hidx j₀)) ⟨fun m ↦ ?_, ?_⟩
        · dsimp only
          split_ifs
          exacts [hg.1 m, (hh.1 _).1]
        · intro m m' hm
          dsimp only
          split_ifs with h1 h2 h2
          · exact hg.2 m m' hm
          · exact fun hr ↦ hg.2 m _ (h1.trans_le (hj₀ _))
              (_root_.trans hr (hRr (hh.1 _).1.2 (hidx _)))
          · omega
          · exact hh.2 _ _ (by omega)
      -- By induction, so are all nodes below the sequence `g`, cut at those of smallest label.
      have hU : ({f | (f ∈ S ∧ φ f ≠ b) ∧ ∃ i, TransGen R f (g i)} ∪
          (L ∪ D)).PartiallyWellOrderedOn r := by
        refine ih (b + 1) (hL.union hD) (fun e he c hc ↦ ?_)
          (fun e he ↦ by have := hφ e he.1.1; have := he.1.2; omega)
          (fun e he ↦ hlink e he.1.1) (fun s hs ↦ hstep s fun i ↦ (hs i).1.1)
        obtain ⟨i, hi⟩ := he.2
        rcases hS _ he.1.1 c hc with hcS | hcL
        · by_cases hb : φ c = b
          · exact .inr (.inr ⟨⟨hcS, hb⟩, i, .head ⟨hc, hcS⟩ hi⟩)
          · exact .inl ⟨⟨hcS, hb⟩, i, .head ⟨hc, hcS⟩ hi⟩
        · exact .inr (.inl hcL)
      have hC : {c | ∃ i, child c (g i)}.PartiallyWellOrderedOn r := by
        refine hU.mono ?_
        rintro c ⟨i, hc⟩
        rcases hS _ (hg.1 i).1 c hc with hcS | hcL
        · by_cases hb : φ c = b
          · exact .inr (.inr ⟨⟨hcS, hb⟩, i, .single ⟨hc, hcS⟩⟩)
          · exact .inl ⟨⟨hcS, hb⟩, i, .single ⟨hc, hcS⟩⟩
        · exact .inr (.inl hcL)
      obtain ⟨i, j, hij, h⟩ := hstep g (fun i ↦ (hg.1 i).1) hC
      exact hg.2 i j hij h
    refine (ih (b + 1) (S := {e ∈ S | φ e ≠ b}) (hL.union h₀) (fun e he c hc ↦ ?_)
      (fun e he ↦ by have := hφ e he.1; have := he.2; omega) (fun e he ↦ hlink e he.1)
      (fun s hs ↦ hstep s fun i ↦ (hs i).1)).mono ?_
    · rcases hS _ he.1 c hc with hcS | hcL
      · by_cases hb : φ c = b
        exacts [.inr (.inr ⟨hcS, hb⟩), .inl ⟨hcS, hb⟩]
      · exact .inr (.inl hcL)
    · rintro e (he | he)
      · by_cases hb : φ e = b
        exacts [.inr (.inr ⟨he, hb⟩), .inl ⟨he, hb⟩]
      · exact .inr (.inl he)

end Set.PartiallyWellOrderedOn

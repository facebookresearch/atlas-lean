/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.WordPartition
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Eligible opposite centers in the actual inner reserve
-/

namespace MathlibExt.Combinatorics.UniversalCycles

private theorem fresh_extensions {V : Type*} [DecidableEq V] (S Y F : Finset V) (ys : Y ⊆ S)
    {r D : ℕ} (T G : Finset (Finset V)) (area : ∀ e ∈ T, e ⊆ F ∧ e ⊆ S ∧ e.card = r)
    (loss : ∀ e ∈ T, ((S.powersetCard (r + 1) \ G).filter (e ⊆ ·)).card ≤ D) :
    Y.card - F.card - T.card*D ≤ (Y.filter fun z ↦ z ∉ F ∧ ∀ e ∈ T, insert z e ∈ G).card := by
  classical
  let free := Y \ F
  let bad (e : Finset V) := free.filter fun z ↦ insert z e ∉ G
  let good := Y.filter fun z ↦ z ∉ F ∧ ∀ e ∈ T, insert z e ∈ G
  have count (e : Finset V) (he : e ∈ T) : (bad e).card ≤ D := by
    apply le_trans _ (loss e he)
    apply Finset.card_le_card_of_injOn (fun v ↦ insert v e)
    · intro v hv; obtain ⟨vf,gone⟩ := Finset.mem_filter.mp hv
      obtain ⟨vy,out⟩ := Finset.mem_sdiff.mp vf
      refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.insert_subset (ys vy) (area e he).2.1,?_⟩,gone⟩,Finset.subset_insert _ _⟩
      rw [Finset.card_insert_of_notMem (fun h ↦ out ((area e he).1 h)),(area e he).2.2]
    · intro v hv w _ eq; change insert v e = insert w e at eq
      exact (Finset.mem_insert.mp (eq ▸ Finset.mem_insert_self v e)).resolve_right (fun h ↦
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).2 ((area e he).1 h))
  have cover : free ⊆ good ∪ T.biUnion bad := by
    intro z hz; by_cases ok : ∀ e ∈ T, insert z e ∈ G
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨(Finset.mem_sdiff.mp hz).1,(Finset.mem_sdiff.mp hz).2,ok⟩)
    · push Not at ok; obtain ⟨e,et,gone⟩ := ok
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e,et,Finset.mem_filter.mpr ⟨hz,gone⟩⟩)
  have price := ((Finset.card_le_card cover).trans (Finset.card_union_le ..)).trans
    (Nat.add_le_add_left (Finset.card_biUnion_le_card_mul T bad D count) good.card)
  have cut := Finset.card_sdiff_add_card_inter Y F
  have overlap := Finset.card_le_card (Finset.inter_subset_right (s₁ := Y) (s₂ := F))
  change Y.card - F.card - T.card*D ≤ good.card; change (Y \ F).card ≤ _ at price; omega

/-- **Center supply for the actual opposite word.** Inside $S$, let $Y\subseteq S$ be
any permitted pool. A simple forward word $p$ of length $2r$, with $r>0$, has its letters
in $S$. Suppose the opposite word $b$ uses letters of $p$ and its $r+1$ windows each
have at most $D$ missing extensions in the actual inner reserve $G$ relative to $S$.
At least $|Y|-2r-(r + 1)D$ centers in $Y$ avoid the entire forward word and extend every
opposite face into $G$, with truncated subtraction. No separate density assumption on
faces not used by the word is needed.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: common extensions;
opposite-word center estimate)][glockJoosKuhnOsthus2020]. -/
public theorem opposite_centers_from_inner_defect {V : Type*} [DecidableEq V] {r D : ℕ}
    (hr : 0 < r) (S Y : Finset V) (ys : Y ⊆ S) (G : Finset (Finset V))
    (p b : Fin (r + (r + 1) - 1) ↪ V) (pin : ∀ i, p i ∈ S)
    (bin : ∀ i, b i ∈ Finset.univ.image p) : let O := pathCopy r (r + 1) b
    (∀ e ∈ O, ((S.powersetCard (r + 1) \ G).filter (e ⊆ ·)).card ≤ D) →
      Y.card - 2*r - (r + 1)*D ≤ (Y.filter fun z ↦ z ∉ Finset.univ.image p ∧
        ∀ e ∈ O, insert z e ∈ G).card := by
  classical
  intro O loss
  have out := fresh_extensions S Y (Finset.univ.image p) ys O G (fun e he ↦ by
    obtain ⟨shape,rank⟩ := path_window_support b he
    have sub := shape.trans (Finset.image_subset_iff.mpr (fun i _ ↦ bin i))
    exact ⟨sub,sub.trans (Finset.image_subset_iff.mpr (fun i _ ↦ pin i)),rank⟩) loss
  rw [Finset.card_image_of_injective _ p.injective,Finset.card_univ,Fintype.card_fin,
    show O.card = r+1 from card_path_copy hr b] at out
  simpa only [show r + (r + 1) - 1 = 2*r by omega] using out

end MathlibExt.Combinatorics.UniversalCycles

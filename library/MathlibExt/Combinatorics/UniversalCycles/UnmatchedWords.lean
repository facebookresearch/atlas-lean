/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.ExactMixedLinks
import MathlibExt.Combinatorics.UniversalCycles.LayerIteration

/-!
# Turning the paired bulk of an unmatched tag into ordinary liftable words
-/

namespace MathlibExt.Combinatorics.UniversalCycles

/- **Ordinary orientation of an unmatched paired bulk.** For a paired partition of
$B$, retain the forward words as the indices. They partition $B$, and their actual
half-swaps still have pairwise disjoint face families. In particular every face occurs
in the opposite of at most one such word. This is an incidence bound before the lift,
not a degree-one bound on physical expenditure.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs* (link
paths; reading an unmatched paired orientation derived here)][glockJoosKuhnOsthus2020]. -/
private theorem orient_unmatched_bulk {V : Type*} [DecidableEq V] (r : ℕ) (B : Finset (Finset V))
    (paired : HasPairedPathPartition r B) : ∃ W : Finset (Fin (r + (r + 1) - 1) ↪ V),
      (↑W : Set (Fin (r + (r + 1) - 1) ↪ V)).PairwiseDisjoint (pathCopy r (r + 1)) ∧
      W.biUnion (pathCopy r (r + 1)) = B ∧ ∀ f : Finset V,
        (W.filter fun w ↦ f ∈ pathCopy r (r + 1) (oppositeWord r w)).card ≤ 1 := by
  classical
  obtain ⟨C,swap,parts⟩ := paired
  let front := fun w : Bool → (Fin (r + (r + 1) - 1) ↪ V) ↦ w false
  let W := C.image front
  refine ⟨W,?_,?_,fun f ↦ ?_⟩
  · intro i hi j hj ne; obtain ⟨p,pc,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨q,qc,rfl⟩ := Finset.mem_image.mp hj
    exact (parts false).1 pc qc (fun h ↦ ne (congrArg front h))
  · rw [show W = C.image front from rfl,Finset.image_biUnion]; exact (parts false).2
  · apply Finset.card_le_one.mpr; intro i hi j hj
    obtain ⟨wi,fi⟩ := Finset.mem_filter.mp hi; obtain ⟨wj,fj⟩ := Finset.mem_filter.mp hj
    obtain ⟨p,pc,rfl⟩ := Finset.mem_image.mp wi; obtain ⟨q,qc,rfl⟩ := Finset.mem_image.mp wj
    have eq (z) (hz : z ∈ C) : oppositeWord r (front z) = z true :=
      Function.Embedding.ext fun l ↦ (oppositeWord_apply r (z false) l).trans (swap z hz l).symm
    rw [eq p pc] at fi; rw [eq q qc] at fj
    by_contra ne; exact Finset.disjoint_left.mp ((parts true).1 pc qc fun h ↦ ne (congrArg front h))
      fi fj

/-- **Exact ordinary decomposition for one unmatched exterior link.** Fix $r\ge2$ and
$a>0$. Choose the host tolerance before any output denominator $t>0$. For a sufficiently
large alphabet, assume $Y$ has size at least $n/a$, its tag lies outside, and a divisible
sheet on $Y$ has at most $n/d$ missing extensions through every $(r-1)$-face. It splits
exactly into simple paths with opposite multiplicity at most $n/t$. No second physical
tag, parity assumption, or preassigned terminal paths are needed.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: link paths; single-sheet
exact decomposition)][glockJoosKuhnOsthus2020]. -/
public theorem fixed_density_unmatched_words (r a : ℕ) (hr : 2 ≤ r) (ha : 0 < a) :
    ∃ d : ℕ, 0 < d ∧ ∀ t > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ (Y : Finset (Fin n)) (x : Fin n)
      (K : Finset (Finset (Fin n))), n ≤ a * Y.card → x ∉ Y → K ⊆ Y.powersetCard r →
      r + 1 ∣ K.card → (∀ s : Finset (Fin n), s.card = r-1 →
        ((Y.powersetCard r \ K).filter (s ⊆ ·)).card ≤ n/d) →
      ∃ R : Finset (Fin (r + (r + 1) - 1) ↪ Fin n),
        (↑R : Set (Fin (r + (r + 1) - 1) ↪ Fin n)).PairwiseDisjoint (pathCopy r (r + 1)) ∧
        R.biUnion (pathCopy r (r + 1)) = K ∧ ∀ s : Finset (Fin n), s.card = r →
          (R.filter fun w ↦ s ∈ pathCopy r (r+1) (oppositeWord r w)).card ≤ n/t := by
  classical
  obtain ⟨d,dp,get⟩ := fixed_density_mixed_links r a 1 hr ha
  refine ⟨d,dp,fun t ht ↦ ?_⟩; obtain ⟨N,go⟩ := get (2*t) (by omega)
  refine ⟨max N (max d (2*t)),?_⟩
  intro n big Y x K pool out sub div holes
  let tag : Unit ↪ Fin n := ⟨fun _ ↦ x,fun _ _ _ ↦ Subsingleton.elim ..⟩
  have one : 1 ≤ n/d := (Nat.le_div_iff_mul_le dp).mpr (by omega)
  let M := Y.powersetCard r \ K
  have initial (s : Finset (Fin n)) (hs : s.card = r) : ((ownedCones tag Finset.univ
      (fun _ ↦ M)).filter (s ⊆ ·)).card ≤ n/d := by
    have eq : ownedCones tag Finset.univ (fun _ ↦ M) = M.image (insert x) := by
      change (Finset.univ : Finset Unit).biUnion (fun _ ↦ M.image (insert x)) = _
      simp
    rw [eq]; by_cases present : x ∈ s
    · let f := s.erase x
      have fc : f.card = r-1 := by dsimp only [f]; rw [Finset.card_erase_of_mem present,hs]
      apply le_trans _ ((Finset.card_image_le (s := M.filter (f ⊆ ·)) (f := insert x)).trans
        (holes f fc)); apply Finset.card_le_card; intro e he
      obtain ⟨hit,inc⟩ := Finset.mem_filter.mp he; obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hit
      exact Finset.mem_image_of_mem (insert x) (Finset.mem_filter.mpr ⟨hz,fun v hv ↦
        (Finset.mem_insert.mp (inc (Finset.mem_erase.mp hv).2)).resolve_left
          (Finset.mem_erase.mp hv).1⟩)
    · apply le_trans _ one; apply Finset.card_le_one.mpr; intro e he l hl
      have unique (e) (he : e ∈ (M.image (insert x)).filter (s ⊆ ·)) : e = insert x s := by
        obtain ⟨hit,inc⟩ := Finset.mem_filter.mp he; obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hit
        have sf : s ⊆ f := fun v hv ↦ (Finset.mem_insert.mp (inc hv)).resolve_left
          (fun h ↦ present (h ▸ hv))
        exact congrArg (insert x) (Finset.eq_of_subset_of_card_le sf
          ((Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hf).1).2.trans hs.symm).le).symm
      exact (unique e he).trans (unique l hl).symm
  have yp : 0 < Y.card := by
    by_contra no
    have zero : Y.card = 0 := by omega
    rw [zero,Nat.mul_zero] at pool; omega
  obtain ⟨B,R,split,cap⟩ := go n ((le_max_left ..).trans big) Unit Y tag (fun _ ↦ K) pool
    (by simp only [Fintype.card_unit,Nat.one_mul]; exact yp)
    (fun _ ↦ out) (fun _ ↦ ⟨sub,div⟩) initial
  obtain ⟨part,sep,apart,eq⟩ := split ()
  obtain ⟨W,ws,wc,budget⟩ := orient_unmatched_bulk r _ part
  let F := pathCopy (V := Fin n) r (r+1)
  have dis : Disjoint (W.biUnion F) ((R ()).biUnion F) := wc.symm ▸ apart
  have cross {p q} (hp : p ∈ W) (hq : q ∈ R ()) : Disjoint (F p) (F q) :=
    dis.mono (Finset.subset_biUnion_of_mem F hp) (Finset.subset_biUnion_of_mem F hq)
  refine ⟨W ∪ R (),?_,by rw [Finset.union_biUnion,wc,eq],fun s hs ↦ ?_⟩
  · intro p hp q hq ne; rcases Finset.mem_union.mp hp with hp | hp
    · exact (Finset.mem_union.mp hq).elim (fun h ↦ ws hp h ne) (cross hp)
    · exact (Finset.mem_union.mp hq).elim (fun h ↦ (cross h hp).symm) (fun h ↦ sep hp h ne)
  · rw [Finset.filter_union]; apply (Finset.card_union_le ..).trans
    have rowCost := cap s hs
    rw [markedWords,Finset.card_sigma] at rowCost; simp only [Fintype.sum_unique] at rowCost
    have half : 1 ≤ n/(2*t) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    exact (Nat.add_le_add ((budget s).trans half) rowCost).trans (split_face_budget ht le_rfl)

end MathlibExt.Combinatorics.UniversalCycles

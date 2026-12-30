/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.RunResidue
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# A terminal reserve in the original physical alphabet
-/

namespace MathlibExt.Combinatorics.UniversalCycles

/-- **Exact link of a represented sheet.** For an owner $i$ in the cohort, the link
of the tagged union is precisely its specified sheet, when tags are injective and
exterior and all base faces are on $Y$.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: vertex
links)][glockJoosKuhnOsthus2020]. -/
public theorem owned_link_eq {I W : Type*} [DecidableEq W] {x : I ↪ W} {Y : Finset W}
    {P : Finset I} {K : I → Finset (Finset W)} {i : I} (hi : i ∈ P) (out : x i ∉ Y)
    (sub : ∀ j ∈ P, ∀ e ∈ K j, e ⊆ Y) : vertexLink (ownedCones x P K) (x i) = K i := by
  ext f; rw [mem_owned_link out sub]; simp [hi]

/-- **Tagged missing-degree controls a local sheet star.** With distinct exterior tags,
if at most $D$ missing cones contain a physical $r$-set, then each owner's missing
$(r-1)$-star in the inner alphabet has size at most $D$, for $r>0$. This also covers
roots not inside the alphabet, for which that star is empty.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: local link
degree)][glockJoosKuhnOsthus2020]. -/
public theorem owned_hole_degree {I W : Type*} [Fintype I] [DecidableEq W] (x : I ↪ W)
    (Y : Finset W) (K : I → Finset (Finset W)) {r D : ℕ} (hr : 0 < r) (out : ∀ i, x i ∉ Y)
    (bound : ∀ s : Finset W, s.card = r → ((ownedCones x Finset.univ
      (fun i ↦ Y.powersetCard r \ K i)).filter (s ⊆ ·)).card ≤ D) (i : I) (s : Finset W)
    (hs : s.card = r-1) : ((Y.powersetCard r \ K i).filter (s ⊆ ·)).card ≤ D := by
  classical
  by_cases sy : s ⊆ Y
  · have sr : (insert (x i) s).card = r := by
      rw [Finset.card_insert_of_notMem (fun h ↦ out i (sy h)),hs]; omega
    apply le_trans _ (bound _ sr)
    apply Finset.card_le_card_of_injOn (insert (x i))
    · intro f hf; obtain ⟨gone,inc⟩ := Finset.mem_filter.mp hf
      exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,
        Finset.mem_image_of_mem _ gone⟩,Finset.insert_subset_insert _ inc⟩
    · intro f hf g hg eq
      have fresh {e} (he : e ∈ (Y.powersetCard r \ K i).filter (s ⊆ ·)) : x i ∉ e := fun h ↦
        out i ((Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp he).1).1).1 h)
      simpa only [Finset.erase_insert (fresh hf),Finset.erase_insert (fresh hg)] using
        congrArg (fun e : Finset W ↦ e.erase (x i)) eq
  · rw [Finset.filter_eq_empty_iff.mpr (fun e he inc ↦ sy (inc.trans
      (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp he).1).1)),Finset.card_empty]
    exact Nat.zero_le _

/-- **Physical degree of reserved menus on an induced alphabet.** Each sheet has at
most $h$ reserved rank-$r$ faces on $Y$. If every such face meets its sheet's auxiliary
support and each letter lies in at most $c$ supports, the reserved cones have maximum
$r$-degree at most $\max(h,rc)$. The tags must be distinct and outside $Y$.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: reserving absorbers; incidence on an induced alphabet)][glockKuhnLoOsthus2023]. -/
public theorem owned_reserve_degree {I W : Type*} [Fintype I] [DecidableEq W] (Y : Finset W)
    (x : I ↪ W) (A : I → Finset (Finset W)) (T : I → Finset W) {r h c : ℕ}
    (out : ∀ i, x i ∉ Y) (sz : ∀ i, (A i).card ≤ h) (area : ∀ i, ∀ e ∈ A i,
      e ⊆ Y ∧ e.card = r ∧ (e ∩ T i).Nonempty)
    (reuse : ∀ v, (Finset.univ.filter fun i ↦ v ∈ T i).card ≤ c) (s : Finset W) (hs : s.card = r) :
    ((ownedCones x Finset.univ A).filter (s ⊆ ·)).card ≤ max h (r*c) := by
  classical
  let E := (ownedCones x Finset.univ A).filter (s ⊆ ·)
  by_cases inner : s ⊆ Y
  · let J := Finset.univ.filter fun i ↦ s ∈ A i
    let pop (v : W) := Finset.univ.filter fun i ↦ v ∈ T i
    have covers : J ⊆ s.biUnion pop := by
      intro i hi; obtain ⟨v,hit⟩ := (area i s (Finset.mem_filter.mp hi).2).2.2
      exact Finset.mem_biUnion.mpr ⟨v,(Finset.mem_inter.mp hit).1,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,(Finset.mem_inter.mp hit).2⟩⟩
    have cnt := (Finset.card_le_card covers).trans (Finset.card_biUnion_le_card_mul s pop c
      (fun v _ ↦ reuse v)); rw [hs] at cnt
    apply le_trans _ (le_max_right h (r*c)); apply le_trans _ cnt
    apply le_trans _ (Finset.card_image_le (s := J) (f := fun i ↦ insert (x i) s))
    apply Finset.card_le_card; intro e he; obtain ⟨mem,inc⟩ := Finset.mem_filter.mp he
    obtain ⟨i,_,hit⟩ := Finset.mem_biUnion.mp mem; obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hit
    have sub : s ⊆ f := fun v hv ↦ (Finset.mem_insert.mp (inc hv)).resolve_left
      (fun eq ↦ out i (eq ▸ inner hv))
    have eq := Finset.eq_of_subset_of_card_le sub (((area i f hf).2.1).trans hs.symm).le
    subst f; exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf⟩,rfl⟩
  · obtain ⟨v,vs,vy⟩ := Finset.not_subset.mp inner
    have one {e} (he : e ∈ E) : ∃ i, x i = v ∧ e ∈ (A i).image (insert (x i)) := by
      obtain ⟨mem,inc⟩ := Finset.mem_filter.mp he
      obtain ⟨i,_,hit⟩ := Finset.mem_biUnion.mp mem; obtain ⟨f,hf,eq⟩ := Finset.mem_image.mp hit
      exact ⟨i,((Finset.mem_insert.mp (eq.symm ▸ inc vs)).resolve_right
        (fun h ↦ vy ((area i f hf).1 h))).symm,hit⟩
    by_cases has : E.Nonempty
    · obtain ⟨e,he⟩ := has; obtain ⟨i,iv,_⟩ := one he
      apply le_trans _ (le_max_left h (r*c)); apply le_trans _ ((Finset.card_image_le
        (f := insert (x i))).trans (sz i)); apply Finset.card_le_card; intro e he
      obtain ⟨j,jv,hit⟩ := one he; obtain rfl := x.injective (jv.trans iv.symm); exact hit
    · change E.card ≤ _; rw [Finset.not_nonempty_iff_eq_empty.mp has,Finset.card_empty]
      exact Nat.zero_le _

/-- **Recovering the host from its tagged holes.** When $K_i$ is a subfamily of the
rank-$r$ edges on $Y$, subtracting the cones of its missing faces from the full cohort
leaves exactly the cones of its live faces. Distinct exterior tags prevent cross-sheet
subtractions.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: vertex links; sheetwise
subtraction)][glockJoosKuhnOsthus2020]. -/
public theorem subtract_owned_holes {I W : Type*} [Fintype I] [DecidableEq W] (x : I ↪ W)
    (Y : Finset W) (r : ℕ) (K : I → Finset (Finset W)) (out : ∀ i, x i ∉ Y)
    (sub : ∀ i, K i ⊆ Y.powersetCard r) : cohortCones r x Finset.univ Y \
      ownedCones x Finset.univ (fun i ↦ Y.powersetCard r \ K i) = ownedCones x Finset.univ K := by
  classical
  let D := ownedCones x Finset.univ (fun i ↦ Y.powersetCard r \ K i)
  have test (i) (f : Finset W) (hf : f ∈ Y.powersetCard r) : insert (x i) f ∈ D ↔ f ∉ K i := by
    have away : x i ∉ f := fun h ↦ out i ((Finset.mem_powersetCard.mp hf).1 h)
    have link := owned_link_eq (P := Finset.univ) (Finset.mem_univ i) (out i)
      (K := fun j ↦ Y.powersetCard r \ K j) (fun _ _ _ h ↦
        (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp h).1).1)
    have eq := Finset.ext_iff.mp link f
    simpa only [D,mem_vertexLink,away,not_false_eq_true,true_and,Finset.mem_sdiff,hf] using eq
  ext e; constructor
  · intro he; obtain ⟨hit,live⟩ := Finset.mem_sdiff.mp he
    obtain ⟨i,_,cell⟩ := Finset.mem_biUnion.mp hit; obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp cell
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_image_of_mem _
      (not_not.mp (fun absent ↦ live ((test i f hf).mpr absent)))⟩
  · intro he; obtain ⟨i,_,cell⟩ := Finset.mem_biUnion.mp he
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp cell
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,
      Finset.mem_image_of_mem _ (sub i hf)⟩,fun h ↦ (test i f (sub i hf)).mp h hf⟩

end MathlibExt.Combinatorics.UniversalCycles

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.DyadicArenas
public import MathlibExt.Combinatorics.UniversalCycles.PhysicalDefect

/-!
# From the inherited two tagged tests back to physical holes on a cohort
-/

namespace MathlibExt.Combinatorics.UniversalCycles

/-- **Physical holes on a subcohort of a defect-controlled block.** Let $r>0$, let $Q\subseteq P$
and give the owners distinct tags, exterior to $B$ for all owners in $P$. Suppose the local
extension and cross-owner tests for the tagged links of the hole family $D$ on $(B,P)$ are
bounded by $u\ge0$. Then for every physical $r$-set, at most $u$ cones belonging to $D$ from the
subcohort $Q$ on $B$ contain that set.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: vortex accounting; converting joint inherited defects to physical
degree)][glockKuhnLoOsthus2023]. -/
public theorem physical_holes_from_tagged_defect {I W : Type*} [DecidableEq W] (r : ℕ) (hr : 0 < r)
    (B : Finset W) (P Q : Finset I) (sub : Q ⊆ P) (x : I ↪ W) (out : ∀ i ∈ P, x i ∉ B)
    (D : Finset (Finset W)) {u : ℝ} (nn : 0 ≤ u)
    (defect : TaggedDefect r B P (fun _ i ↦ vertexLink D (x i)) u)
    (s : Finset W) (hs : s.card = r) :
    (((cohortCones r x Q B ∩ D).filter (s ⊆ ·)).card : ℝ) ≤ u := by
  classical
  let E := (cohortCones r x Q B ∩ D).filter (s ⊆ ·)
  have read {e : Finset W} (he : e ∈ E) : ∃ i ∈ P, ∃ f ∈ B.powersetCard r, insert (x i) f = e := by
    obtain ⟨i,hi,hit⟩ := Finset.mem_biUnion.mp (Finset.mem_inter.mp (Finset.mem_filter.mp he).1).1
    obtain ⟨f,hf,eq⟩ := Finset.mem_image.mp hit; exact ⟨i,sub hi,f,hf,eq⟩
  have hole {e : Finset W} (he : e ∈ E) := (Finset.mem_inter.mp (Finset.mem_filter.mp he).1).2
  by_cases inner : s ⊆ B
  · apply le_trans _ (defect.2 false s (Finset.mem_powersetCard.mpr ⟨inner,hs⟩))
    apply Nat.cast_le.mpr
    let J := P.filter fun i ↦ s ∈ vertexLink D (x i)
    apply le_trans _ (Finset.card_image_le (s := J) (f := fun i ↦ insert (x i) s))
    apply Finset.card_le_card; intro e he; obtain ⟨i,hi,f,hf,rfl⟩ := read he
    have sb : s ⊆ f := fun v hv ↦
      (Finset.mem_insert.mp ((Finset.mem_filter.mp he).2 hv)).resolve_left
        (fun eq ↦ out i hi (eq ▸ inner hv))
    have eq := Finset.eq_of_subset_of_card_le sb
      ((Finset.mem_powersetCard.mp hf).2.trans hs.symm).le
    subst f; exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,mem_vertexLink.mpr
      ⟨fun z ↦ out i hi (inner z),hole he⟩⟩,rfl⟩
  · obtain ⟨y,ys,yb⟩ := Finset.not_subset.mp inner
    by_cases empty : E = ∅
    · change (E.card : ℝ) ≤ u; simpa only [empty,Finset.card_empty,Nat.cast_zero] using nn
    obtain ⟨e,he⟩ := Finset.nonempty_iff_ne_empty.mpr empty
    obtain ⟨i,hi,f,hf,eq⟩ := read he
    have idTag {i} {e f : Finset W} (he : e ∈ E) (hf : f ∈ B.powersetCard r)
        (eq : insert (x i) f = e) : y = x i :=
      (Finset.mem_insert.mp (eq.symm ▸ (Finset.mem_filter.mp he).2 ys)).resolve_right
        (fun h ↦ yb ((Finset.mem_powersetCard.mp hf).1 h))
    have yi := idTag he hf eq
    let t := s.erase y
    have inc {e f : Finset W} (he : e ∈ E) (eq : insert y f = e) : t ⊆ f := fun v hv ↦
      (Finset.mem_insert.mp (eq.symm ▸ (Finset.mem_filter.mp he).2
        (Finset.mem_erase.mp hv).2)).resolve_left (Finset.mem_erase.mp hv).1
    have tb := (inc he (yi.symm ▸ eq)).trans (Finset.mem_powersetCard.mp hf).1
    have tc : t.card = r-1 := by dsimp only [t]; rw [Finset.card_erase_of_mem ys,hs]
    apply le_trans _ (defect.1 false i hi t (Finset.mem_powersetCard.mpr ⟨tb,tc⟩))
    apply Nat.cast_le.mpr
    let T := B.filter fun v ↦ v ∉ t ∧ insert v t ∈ vertexLink D (x i)
    apply le_trans _ (Finset.card_image_le (s := T) (f := fun v ↦ insert v s))
    apply Finset.card_le_card; intro e he; obtain ⟨j,_,f,hf,eq⟩ := read he
    have jy := idTag he hf eq; rw [← jy] at eq
    have subf := inc he eq; obtain ⟨fb,fc⟩ := Finset.mem_powersetCard.mp hf
    have one : (f \ t).card = 1 := by rw [Finset.card_sdiff_of_subset subf,tc,fc]; omega
    obtain ⟨z,single⟩ := Finset.card_eq_one.mp one
    have hit := Finset.mem_sdiff.mp (single.symm ▸ Finset.mem_singleton_self z)
    have cover : insert z t = f := by
      have h := Finset.union_sdiff_of_subset subf; rwa [single,Finset.union_singleton] at h
    refine Finset.mem_image.mpr ⟨z,Finset.mem_filter.mpr ⟨fb hit.1,hit.2,?_⟩,?_⟩
    · rw [cover,← yi]; exact mem_vertexLink.mpr ⟨fun h ↦ yb (fb h),eq.symm ▸ hole he⟩
    · rw [← Finset.insert_erase ys]; change insert z (insert y t) = e
      rw [Finset.insert_comm,cover,eq]

end MathlibExt.Combinatorics.UniversalCycles

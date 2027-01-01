/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FreeGroup.BranchBasis

/-!
# Simultaneous refinement of finitely many cylinders

If every pair of disjoint prefix cylinders can be refined to satisfy a relation across the
pair, finitely many cylinders can be refined simultaneously. For a nonprincipal ultrafilter on
the natural numbers this gives a rich tree whose distinct branches satisfy the relation.

## References

* [W. C. Holland, A. H. Mekler and S. Shelah, *Lawless Order*
  (finite-family extension of Lemma 2.4, p. 393)][hollandMeklerShelah1985].
-/

open Set Filter
namespace MathlibExt.GroupTheory.FreeGroupOrderCarrier

open PiNat (cylinder)

private theorem finite_pairs {D : Carrier → Carrier → Prop}
    (pair : ∀ n a b, b ∉ cylinder a n → ∃ k > n, ∃ a' b', a' ∈ cylinder a n ∧ b' ∈ cylinder b n ∧
      ∀ x y, x ∈ cylinder a' k → y ∈ cylinder b' k → D x y)
    (n : ℕ) (s : Finset (Carrier × Carrier)) :
    ∃ k > n, ∃ e : Carrier → Carrier, (∀ a, e a ∈ cylinder a n) ∧
      ∀ p ∈ s, p.2 ∉ cylinder p.1 n → ∀ x y,
        x ∈ cylinder (e p.1) k → y ∈ cylinder (e p.2) k → D x y := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨n+1,by omega,id,fun _ _ _ ↦ rfl,by simp⟩
  | insert p s _ ih =>
    obtain ⟨a,b⟩ := p
    obtain ⟨k,hk,e,he,hsep⟩ := ih
    by_cases h : b ∈ cylinder a n
    · refine ⟨k,hk,e,he,?_⟩
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hs
      · exact fun hn ↦ (hn h).elim
      · exact hsep p hs
    have h' : e b ∉ cylinder (e a) k := fun hg ↦ h (fun j hj ↦
      (he b j hj).symm.trans ((hg j (hj.trans hk)).trans (he a j hj)))
    obtain ⟨l,hl,c,d,hc,hd,hcd⟩ := pair k _ _ h'
    let f (u : Carrier) := if u = a then c else if u = b then d else e u
    have hab : b ≠ a := fun hba ↦ h (hba ▸ fun _ _ ↦ rfl)
    have hkeep (u : Carrier) : f u ∈ cylinder (e u) k := by
      by_cases ha : u = a
      · simpa [f,ha] using hc
      · by_cases hb : u = b
        · simpa [f,hb,hab] using hd
        · simp [f, ha, hb]
    refine ⟨l,hk.trans hl,f,fun u j hj ↦ (hkeep u j (hj.trans hk)).trans (he u j hj), ?_⟩
    intro p hp hn x y hx hy
    rcases Finset.mem_insert.mp hp with rfl | hs
    · exact hcd x y (by simpa [f] using hx) (by simpa [f,hab] using hy)
    · exact hsep p hs hn x y (fun j hj ↦ (hx j (hj.trans hl)).trans (hkeep p.1 j hj))
        (fun j hj ↦ (hy j (hj.trans hl)).trans (hkeep p.2 j hj))

/-- **Pair refinement produces a separating rich tree.** Fix a nonprincipal ultrafilter on the
natural numbers. If every pair of disjoint prefix cylinders has subcylinders across which all
pairs of points satisfy a relation, then some rich tree has that relation between every two
distinct branches. -/
public theorem exists_rich_tree_of_pairs {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ cofinite)
    {D : Carrier → Carrier → Prop} (pair : ∀ n a b, b ∉ cylinder a n →
      ∃ k > n, ∃ a' b', a' ∈ cylinder a n ∧ b' ∈ cylinder b n ∧
        ∀ x y, x ∈ cylinder a' k → y ∈ cylinder b' k → D x y) :
    ∃ T, Rich U T ∧ ∀ x ∈ treeSet T, ∀ y ∈ treeSet T, x ≠ y → D x y := by
  classical
  apply (exists_separated_branches 0 1 D U hU _).imp
  · exact fun T h ↦ ⟨h.1,h.2.2⟩
  · intro n _ s hs _
    obtain ⟨k,hk,e,he,hsep⟩ := finite_pairs pair n (hs.toFinset ×ˢ hs.toFinset)
    exact ⟨k,hk,e,fun a _ ↦ he a,fun a ha b hb ↦ hsep (a,b)
      (Finset.mem_product.mpr ⟨hs.mem_toFinset.mpr ha,hs.mem_toFinset.mpr hb⟩)⟩

end MathlibExt.GroupTheory.FreeGroupOrderCarrier

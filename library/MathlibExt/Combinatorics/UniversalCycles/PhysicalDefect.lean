/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.TaggedBisection
public import MathlibExt.Combinatorics.UniversalCycles.LinkGridRule

/-!
# Fixed holes induced by physical exterior centers
-/

namespace MathlibExt.Combinatorics.UniversalCycles

private theorem image_cap {V A : Type*} [DecidableEq V] (C : Finset A) (g : A → V)
    (R : Finset V) (s : Finset V) (fresh : ∀ i ∈ C, g i ∉ s) (inj : Set.InjOn g C)
    (D : Finset (Finset V)) (hit : ∀ i ∈ C, insert (g i) s ∈ D) (rs : R ⊆ s) :
    C.card ≤ (D.filter (R ⊆ ·)).card := by
  apply Finset.card_le_card_of_injOn (fun i ↦ insert (g i) s)
  · exact fun i hi ↦ Finset.mem_filter.mpr ⟨hit i hi, rs.trans (Finset.subset_insert ..)⟩
  · intro i hi j hj eq
    change insert (g i) s = insert (g j) s at eq
    exact inj hi hj ((Finset.mem_insert.mp (eq ▸ Finset.mem_insert_self (g i) s)).resolve_right
      (fresh i hi))

/-- **Physical missing codegree controls both tagged incidences at the root.** Let
$r>0$ and put the active vertices in $B$. For each of the two sides, inject the pair
indices into distinct physical centers outside $B$. If the physical hole family on
that side has maximum $r$-degree at most $d$, its links at those centers have joint
tagged defect at most $d$ on $B$. No prior independence of the paired links is needed.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: links; joint physical
codegree transfer)][glockJoosKuhnOsthus2020]. -/
public theorem tagged_defect_of_physical_holes {V I : Type*} [DecidableEq V] {r d : ℕ}
    (hr : 0 < r) (B : Finset V) (P : Finset I) (x : Bool → I ↪ V) (D : Bool → Finset (Finset V))
    (outside : ∀ z, ∀ i ∈ P, x z i ∉ B)
    (degree : ∀ z (s : Finset V), s.card = r → ((D z).filter (s ⊆ ·)).card ≤ d) :
    TaggedDefect r B P (fun z i ↦ vertexLink (D z) (x z i)) d := by
  classical
  constructor
  · intro z i hi s hs
    obtain ⟨sb, size⟩ := Finset.mem_powersetCard.mp hs
    have out := outside z i hi
    let base := insert (x z i) s
    have rank : base.card = r := by
      rw [Finset.card_insert_of_notMem (fun h ↦ out (sb h)), size]; omega
    apply Nat.cast_le.mpr (le_trans _ (degree z base rank))
    apply image_cap _ id base base _ Function.injective_id.injOn _ _ Finset.Subset.rfl
    · intro v hv
      obtain ⟨vb, vs, _⟩ := Finset.mem_filter.mp hv
      exact fun h ↦ (Finset.mem_insert.mp h).elim (fun eq ↦ out (eq ▸ vb)) vs
    · intro v hv
      rw [Finset.insert_comm]
      exact (mem_vertexLink.mp (Finset.mem_filter.mp hv).2.2).2
  · intro z f hf
    apply Nat.cast_le.mpr (le_trans _ (degree z f (Finset.mem_powersetCard.mp hf).2))
    apply image_cap _ (x z) f f _ (x z).injective.injOn _ _ Finset.Subset.rfl
    · exact fun i hi ↦ (mem_vertexLink.mp (Finset.mem_filter.mp hi).2).1
    · exact fun i hi ↦ (mem_vertexLink.mp (Finset.mem_filter.mp hi).2).2

end MathlibExt.Combinatorics.UniversalCycles

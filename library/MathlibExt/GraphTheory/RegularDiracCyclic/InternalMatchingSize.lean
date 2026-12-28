/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.RegularDiracCyclic.InternalMatchingCover
import MathlibExt.GraphTheory.RegularDiracCyclic.CutMoves
import MathlibExt.GraphTheory.RegularDiracCyclic.CleanCut
public import MathlibExt.GraphTheory.RegularDiracCyclic.BalancedCut
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Internal matching size on an unbalanced cut

Internal degree bounds give a large matching when the excess is large. For small excess,
the balanced cover bound supplies a matching on one side after moving back the balancing vertices.
-/

open Finset
namespace SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem edges_covered_le {A U : Finset V} (hu : U ⊆ A)
    (hind : G.IsIndepSet ((A \ U : Finset V) : Set V)) {g : ℕ}
    (hmax : ∀ v ∈ A, (G.neighborFinset v ∩ A).card ≤ g) :
    (G.interedges A A).card ≤ 2 * U.card * g := by
  have sub : G.interedges A A ⊆ G.interedges U A ∪ G.interedges A U := by
    intro e he
    obtain ⟨hx, hy, hxy⟩ := G.mem_interedges_iff.mp he
    by_cases hu₁ : e.1 ∈ U
    · exact mem_union_left _ (G.mem_interedges_iff.mpr ⟨hu₁, hy, hxy⟩)
    by_cases hu₂ : e.2 ∈ U
    · exact mem_union_right _ (G.mem_interedges_iff.mpr ⟨hx, hu₂, hxy⟩)
    · exact (hind (mem_sdiff.mpr ⟨hx, hu₁⟩) (mem_sdiff.mpr ⟨hy, hu₂⟩) hxy.ne hxy).elim
  have hl := (card_le_card sub).trans (card_union_le ..)
  have hsym := G.symm
  rw [show (G.interedges A U).card = (G.interedges U A).card from Rel.card_interedges_comm ..] at hl
  have hh : (G.interedges U A).card ≤ U.card * g := by
    rw [G.card_interedges_eq_sum_card_neighbors]
    exact sum_le_card_nsmul _ _ _ (fun v hv ↦ hmax v (hu hv))
  nlinarith only [hl, hh]

/-- With `n+k` vertices on the larger side and internal maximum degree at most `n/10000`,
there is an internal matching of size at least `2500k` in an `(n+1)`-regular Dirac graph. -/
public theorem large_internal_pair_family {n k g : ℕ} (hn : 0 < n) (hm : Fintype.card V = 2 * n)
    (hreg : ∀ v, G.degree v = n + 1) (A : Finset V) (ha : A.card = n + k) (hg : 10000 * g ≤ n)
    (hmax : ∀ v ∈ A, (G.neighborFinset v ∩ A).card ≤ g) :
    ∃ F : Finset (Finset V), 2500 * k ≤ F.card ∧ (F : Set (Finset V)).PairwiseDisjoint id ∧
      ∀ E ∈ F, E ⊆ A ∧ ∃ x y, G.Adj x y ∧ E = {x, y} := by
  obtain ⟨F, hd, hp, hsize, hind⟩ := G.exists_covering_pair_family A
  refine ⟨F, ?_, hd, hp⟩
  have hU : F.biUnion id ⊆ A := fun v hv ↦ by
    obtain ⟨e, he, hve⟩ := mem_biUnion.mp hv
    exact (hp e he).1 hve
  have upper := G.edges_covered_le hU hind hmax
  rw [hsize] at upper
  have hcard := card_add_card_compl A
  rw [hm] at hcard
  have low : n * k ≤ (G.interedges A A).card := by
    rw [G.card_interedges_eq_sum_card_neighbors]
    apply le_trans (Nat.mul_le_mul_right k (show n ≤ A.card by omega))
    rw [← Nat.cast_id A.card, ← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro v _
    have h := G.neighbor_card_split v A
    rw [hreg] at h
    have hsub : (G.neighborFinset v ∩ Aᶜ).card ≤ Aᶜ.card := card_le_card inter_subset_right
    omega
  have hh := Nat.mul_le_mul_left F.card hg
  have hm' := Nat.mul_le_mul_left 2500 (low.trans upper)
  refine Nat.le_of_mul_le_mul_right (c := n) ?_ hn
  nlinarith only [hh, hm']

/-- For a part with `n+k` vertices there is a matching on one of the two sides of size `f`
with `⌊√n⌋ ≤ 2f+2k+1`, using the balanced-cut cover inequality before undoing the `k` moves. -/
public theorem almost_balanced_internal_pairs {n k : ℕ} (hm : Fintype.card V = 2 * n)
    (hreg : ∀ v, G.degree v = n + 1) (A : Finset V) (ha : A.card = n + k) :
    ∃ D : Finset V, (D = A ∨ D = Aᶜ) ∧ ∃ F : Finset (Finset V), n.sqrt ≤ 2 * F.card + 2 * k + 1 ∧
      (F : Set (Finset V)).PairwiseDisjoint id ∧
      ∀ E ∈ F, E ⊆ D ∧ ∃ x y, G.Adj x y ∧ E = {x, y} := by
  obtain ⟨X, hX, hcard⟩ := exists_subset_card_eq (show n ≤ A.card by omega)
  obtain ⟨F, hd, hp, hF, hi⟩ := G.exists_covering_pair_family X
  obtain ⟨J, hd', hp', hJ, hi'⟩ := G.exists_covering_pair_family Xᶜ
  have sub {D : Finset V} {T : Finset (Finset V)}
      (hh : ∀ E ∈ T, E ⊆ D ∧ ∃ x y, G.Adj x y ∧ E = {x, y}) :
      T.biUnion id ⊆ D := fun z hz ↦ by
    obtain ⟨E, he, hz⟩ := mem_biUnion.mp hz
    exact (hh E he).1 hz
  have bound := G.balanced_cover_product hm hreg hcard (sub hp) (sub hp') hi hi'
  rw [hF, hJ] at bound
  have big {p q : ℕ} (h : p ≤ q) (hb : n + 1 ≤ (2 * p + 1) * (2 * q + 1)) : n.sqrt ≤ 2 * q + 1 := by
    by_contra! hbad
    have hs := Nat.sqrt_le n
    have hbig := Nat.mul_le_mul hbad.le hbad.le
    have h₁ := Nat.mul_le_mul_right (2 * q + 1) (show 2 * p + 1 ≤ 2 * q + 1 by omega)
    omega
  by_cases hlarge : J.card ≤ F.card
  · refine ⟨A, Or.inl rfl, F, ?_, hd, fun E he ↦ ⟨(hp E he).1.trans hX, (hp E he).2⟩⟩
    have hb := big hlarge (mul_comm (2 * F.card + 1) (2 * J.card + 1) ▸ bound)
    omega
  · let K := J.filter (· ⊆ Aᶜ)
    have hsmall := card_lost_disjoint_sets J Xᶜ Aᶜ hd' (fun E he ↦ (hp' E he).1)
    have heq : Xᶜ \ Aᶜ = A \ X := by ext z; simp; tauto
    rw [heq, card_sdiff_of_subset hX, ha, hcard] at hsmall
    have hge := big (le_of_not_ge hlarge) bound
    refine ⟨Aᶜ, Or.inr rfl, K, ?_,
      fun _ hx _ hy hn ↦ hd' (mem_filter.mp hx).1 (mem_filter.mp hy).1 hn,
      fun E he ↦ ⟨(mem_filter.mp he).2, (hp' E (mem_filter.mp he).1).2⟩⟩
    change n.sqrt ≤ 2 * (J.filter (· ⊆ Aᶜ)).card + 2 * k + 1
    omega

end SimpleGraph

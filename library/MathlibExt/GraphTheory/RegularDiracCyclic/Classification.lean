/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.RegularDiracCyclic.CleanCut
import MathlibExt.GraphTheory.RegularDiracCyclic.ThresholdPart
import MathlibExt.GraphTheory.RegularDiracCyclic.BalancedCut
import Mathlib.Tactic.Linarith

/-!
# Classification of regular Dirac graphs

Sparse half-set rectangles give cuts close to two cliques or to a complete bipartite graph.
Here the error budget counts edges and the cross-degree threshold is an integer.

## References

* [N. Draganić, P. Keevash and A. Müyesser, *Cyclic subsets in regular Dirac graphs*
  (Lemma 2.1)][draganic2025cyclic].
-/

namespace SimpleGraph
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A near-balanced cut with few crossing edges and minimum internal degree at least `2n/5`
on each side, for a graph on `2n` vertices and an edge error budget `b`. -/
@[expose] public def IsNearCliqueCut (A : Finset V) (n b : ℕ) : Prop :=
  n ≤ A.card ∧ n * (A.card - n) ≤ 32 * b ∧ (G.interedges A Aᶜ).card ≤ 24 * b ∧
    (∀ v ∈ A, 2 * n ≤ 5 * (G.neighborFinset v ∩ A).card) ∧
    (∀ v ∈ Aᶜ, 2 * n ≤ 5 * (G.neighborFinset v ∩ Aᶜ).card)

/-- A near-balanced cut with at least `n² - 56b` crossing edges, minimum cross-degree `g`,
and maximum internal degree at most `g` on the larger side if the cut is unbalanced. -/
@[expose] public def IsNearBipartiteCut (A : Finset V) (n b g : ℕ) : Prop :=
  n ≤ A.card ∧ n * (A.card - n) ≤ 32 * b ∧ n * n ≤ (G.interedges A Aᶜ).card + 56 * b ∧
    (∀ v ∈ A, g ≤ (G.neighborFinset v ∩ Aᶜ).card) ∧
    (∀ v ∈ Aᶜ, g ≤ (G.neighborFinset v ∩ A).card) ∧
    (n < A.card → ∀ v ∈ A, (G.neighborFinset v ∩ A).card ≤ g)

private theorem internal_complement (A : Finset V) {v : V} (hv : v ∈ A) :
    (G.neighborFinset v ∩ A).card + (Gᶜ.neighborFinset v ∩ A).card + 1 = A.card := by
  have he : (G.neighborFinset v ∩ A) ∪ (Gᶜ.neighborFinset v ∩ A) = A.erase v := by
    ext z
    by_cases hz : z = v <;> simp [hz, compl_adj]
    tauto
  have hd : Disjoint (G.neighborFinset v ∩ A) (Gᶜ.neighborFinset v ∩ A) := by
    apply Finset.disjoint_left.mpr
    intro z hz ht
    have hneg := ((Gᶜ.mem_neighborFinset v z).mp (mem_inter.mp ht).1).2
    exact hneg ((G.mem_neighborFinset v z).mp (mem_inter.mp hz).1)
  rw [← card_union_of_disjoint hd, he, card_erase_add_one hv]

private theorem clique_case {n b : ℕ} (hm : Fintype.card V = 2 * n)
    (hreg : ∀ v, G.degree v = n + 1) {X : Finset V} (hx : X.card = n)
    (he : (G.interedges X Xᶜ).card ≤ 5 * b) : ∃ A, G.IsNearCliqueCut A n b := by
  obtain ⟨A, ha, hsize, hc, hlo, hhi⟩ := G.exists_clean_sparse_cut hm X hx
  exact ⟨A, ha, by omega, by omega, fun v hv ↦ by have h := hlo v hv; rw [hreg] at h; omega,
    fun v hv ↦ by have h := hhi v hv; rw [hreg] at h; omega⟩

private theorem cross_degree_after_clean {n k g : ℕ} (hn : 2 ≤ n) (hm : Fintype.card V = 2 * n)
    (hreg : ∀ v, G.degree v = n + 1) (hg : 10 * g ≤ n) (hk : 10 * k ≤ n) (A : Finset V)
    (hA : A.card ≤ n + k) (v : V) (hv : v ∈ A)
    (hlocal : 5 * Gᶜ.degree v ≤ 10 * (Gᶜ.neighborFinset v ∩ A).card + n) :
    g + k ≤ (G.neighborFinset v ∩ Aᶜ).card := by
  have hi := G.internal_complement A hv
  have hs := G.neighbor_card_split v A
  rw [G.degree_compl, hm, hreg] at hlocal
  rw [hreg] at hs
  omega

private theorem bipartite_case {n b g : ℕ} (hn : 2 ≤ n) (hm : Fintype.card V = 2 * n)
    (hreg : ∀ v, G.degree v = n + 1) (hbudget : 320 * b ≤ n * n) (hg : 10 * g ≤ n)
    {X : Finset V} (hx : X.card = n) (he : (Gᶜ.interedges X Xᶜ).card ≤ 5 * b) :
    ∃ A, G.IsNearBipartiteCut A n b g := by
  obtain ⟨Q, hQ, hcost, hsmall, hlo, hhi⟩ := Gᶜ.exists_clean_sparse_cut hm X hx
  let k := Q.card - n
  have hnk : n * k ≤ 25 * b := by change n * (Q.card - n) ≤ _; omega
  have hk : 10 * k ≤ n := by
    refine Nat.le_of_mul_le_mul_left (c := n) ?_ (by omega)
    calc
      _ = 10 * (n * k) := by ring
      _ ≤ 10 * (25 * b) := Nat.mul_le_mul_left _ hnk
      _ ≤ n * n := by omega
  have hpart := card_add_card_compl Q
  rw [hm] at hpart
  have hsize : Q.card = n + k := by dsimp [k]; omega
  have hother : Qᶜ.card + k = n := by omega
  have qcross (v) (hv : v ∈ Q) :=
    G.cross_degree_after_clean hn hm hreg hg hk Q hsize.le v hv (hlo _ hv)
  have bcross (v) (hv : v ∈ Qᶜ) : g + k ≤ (G.neighborFinset v ∩ Q).card := by
    have h := G.cross_degree_after_clean hn hm hreg hg hk Qᶜ (by omega) v hv (hhi _ hv)
    rwa [compl_compl] at h
  obtain ⟨A, hAQ, ha, moved, maxIn⟩ := G.exists_threshold_part Q hQ g
  have hA := card_le_card hAQ
  have hsub : Qᶜ ⊆ Aᶜ := compl_subset_compl.mpr hAQ
  have hgap : Q.card - A.card ≤ k := by omega
  have hpad := G.card_interedges_le_of_enlargement hAQ (Subset.rfl : Qᶜ ⊆ Qᶜ)
  have he' := card_le_card (G.interedges_mono (s₁ := A) Subset.rfl hsub)
  have hnQ : Qᶜ.card * (Q.card - A.card) ≤ n * k := Nat.mul_le_mul (by omega) hgap
  have hcap := G.card_interedges_add_card_interedges_compl (s := Q) disjoint_compl_right
  have hprod : Q.card * Qᶜ.card + k * k = n * n := by
    rw [hsize]
    nlinarith only [congrArg (n * ·) hother, congrArg (k * ·) hother]
  have hkk : k * k ≤ n * k := Nat.mul_le_mul_right k (by omega)
  simp only [Nat.sub_self, mul_zero, add_zero] at hpad
  refine ⟨A, ha, (Nat.mul_le_mul_left n (show A.card - n ≤ k by omega)).trans (by omega),
    by omega, fun v hv ↦ ?_, fun v hv ↦ ?_, maxIn⟩
  · exact (show g ≤ (G.neighborFinset v ∩ Qᶜ).card by have h := qcross v (hAQ hv); omega).trans
      (card_le_card (inter_subset_inter Subset.rfl hsub))
  · by_cases hvQ : v ∈ Q
    · exact moved v (mem_sdiff.mpr ⟨hvQ, mem_compl.mp hv⟩)
    · have hv' := bcross v (mem_compl.mpr hvQ)
      have hs : G.neighborFinset v ∩ Q ⊆ (G.neighborFinset v ∩ A) ∪ (Q \ A) := by
        intro z hz
        by_cases h : z ∈ A
        · exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp hz).1, h⟩)
        · exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_inter.mp hz).2, h⟩)
      have hh := (card_le_card hs).trans (card_union_le ..)
      rw [card_sdiff_of_subset hAQ] at hh
      omega

/-- A regular Dirac graph either has more than `b` edges on every half-set rectangle, or has
a two-clique or nearly bipartite cut. Here `320b ≤ n²`, `10g ≤ n`, and the order is `2n ≥ 4`. -/
public theorem regular_dirac_cut_cases {n b g : ℕ} (hn : 2 ≤ n) (hm : Fintype.card V = 2 * n)
    (hreg : ∀ v, G.degree v = n + 1) (hbudget : 320 * b ≤ n * n) (hg : 10 * g ≤ n) :
    (∀ X Y : Finset V, X.card = n → Y.card = n → b < (G.interedges X Y).card) ∨
      (∃ A, G.IsNearCliqueCut A n b) ∨ ∃ A, G.IsNearBipartiteCut A n b g := by
  by_cases hd : ∀ X Y : Finset V, X.card = n → Y.card = n → b < (G.interedges X Y).card
  · exact Or.inl hd
  push Not at hd
  obtain ⟨X, Y, hX, hY, hs⟩ := hd
  have hh := G.min_internal_crossing_le_five_mul hm hreg X Y hX hY
  by_cases hcut : (G.interedges X Xᶜ).card ≤ 5 * b
  · exact Or.inr (Or.inl (G.clique_case hm hreg hX hcut))
  have hi : (G.interedges X X).card ≤ 5 * b := by omega
  have hXc : Xᶜ.card = n := by have h := card_add_card_compl X; omega
  have hc := G.card_interedges_add_card_interedges_compl (s := X) disjoint_compl_right
  rw [hX, hXc] at hc
  have hsum : (G.interedges X X).card + (G.interedges X Xᶜ).card = n * (n + 1) := by
    rw [G.card_interedges_eq_sum_card_neighbors, G.card_interedges_eq_sum_card_neighbors,
      ← sum_add_distrib]
    simp only [G.neighbor_card_split, hreg, sum_const, hX, nsmul_eq_mul, Nat.cast_id]
  exact Or.inr (Or.inr (G.bipartite_case hn hm hreg hbudget hg hX
    (by nlinarith only [hc, hsum, hi])))

end SimpleGraph

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.RegularDiracCyclic.BipartiteSample
import MathlibExt.GraphTheory.RegularDiracCyclic.ImbalanceBand
import MathlibExt.GraphTheory.RegularDiracCyclic.RetainedPairs
import Mathlib.Tactic.Linarith

/-!
# Positive-density cyclic samples in the nearly bipartite case

From a positive-mass imbalance window remove the samples with poor sizes or degrees and those
retaining too few matching edges. The surviving samples have a Hamiltonian induced graph.
-/

namespace SimpleGraph
open Finset

/-- In the nearly bipartite case, at least one two-hundredth of all samples contain a
Hamilton cycle on their exact vertex set, uniformly for sufficiently large half-order.

Source: [N. Draganić, P. Keevash and A. Müyesser, *Cyclic subsets in regular Dirac graphs*
(Lemma 2.5)][draganic2025cyclic]. -/
public theorem exists_many_nearBipartite_samples : ∃ N : ℕ, ∀ n ≥ N,
    ∀ G : SimpleGraph (Fin (2 * n)),
    ∀ [DecidableRel G.Adj], ∀ A : Finset (Fin (2 * n)), (∀ v, G.degree v = n + 1) →
    G.IsNearBipartiteCut A n (n * n / 10 ^ 12) (n / 10000) →
    ∃ T : Finset (Finset (Fin (2 * n))), 2 ^ (2 * n) ≤ 200 * T.card ∧
      ∀ S ∈ T, 3 ≤ S.card ∧ (G.induce (S : Set (Fin (2 * n)))).IsHamiltonian := by
  classical
  obtain ⟨N, hN⟩ := eventually_few_halfSizeFailures 5 (10 ^ 6) 200 (by decide)
  refine ⟨max N (10 ^ 12), ?_⟩
  intro n hn G inst A hreg hcut
  have hlarge : 10 ^ 12 ≤ n := by omega
  obtain ⟨D, hside, F, hF, hd, hpairs, U, hU, hband⟩ := G.exists_imbalance_band (Fintype.card_fin _)
    hlarge hreg A hcut
  let B := univ.filter fun S : Finset (Fin (2 * n)) ↦ 9 * (F.filter (· ⊆ S)).card ≤ 2 * F.card
  have hpair (E) (he : E ∈ F) : E.card = 2 := by
    obtain ⟨_, x, y, hxy, rfl⟩ := hpairs E he
    simp [hxy.ne]
  have hbad := card_lower_tail_two_ninths F hpair hd (by rw [Fintype.card_fin]; omega)
  rw [Fintype.card_fin] at hbad
  change F.card * B.card ≤ _ at hbad
  have hB : 200 * B.card ≤ 2 ^ (2 * n) := by
    have h := Nat.mul_le_mul_right B.card hF
    omega
  let X (v : Fin (2 * n)) := G.neighborFinset v ∩ A
  let Y (v : Fin (2 * n)) := G.neighborFinset v ∩ Aᶜ
  let P := insert A (insert Aᶜ (univ.image X ∪ univ.image Y))
  have hc : P.card ≤ 5 * n := by
    have h₀ := card_insert_le A (insert Aᶜ (univ.image X ∪ univ.image Y))
    have h₁ := card_insert_le Aᶜ (univ.image X ∪ univ.image Y)
    have h₂ := card_union_le (univ.image X) (univ.image Y)
    have hx := card_image_le (s := univ) (f := X)
    have hy := card_image_le (s := univ) (f := Y)
    rw [card_univ, Fintype.card_fin] at hx hy
    dsimp only [P]
    omega
  let Z := P.halfSizeSamples (n / 10 ^ 6)
  have hZ : 200 * Zᶜ.card ≤ 2 ^ (2 * n) := hN n (by omega) P hc
  let T := U \ (Zᶜ ∪ B)
  have hcount : U.card ≤ T.card + Zᶜ.card + B.card := by
    have hh := card_sdiff_add_card_inter U (Zᶜ ∪ B)
    have hb := (card_le_card (s := U ∩ (Zᶜ ∪ B)) inter_subset_right).trans (card_union_le Zᶜ B)
    dsimp only [T]
    omega
  refine ⟨T, by omega, ?_⟩
  intro S hs
  obtain ⟨hSU, hgood⟩ := mem_sdiff.mp hs
  have hS : S ∈ Z := by by_contra hx; exact hgood (mem_union_left B (mem_compl.mpr hx))
  have hSB : S ∉ B := fun h ↦ hgood (mem_union_right _ h)
  have hfits : ∀ R ∈ P, HalfSizeFits (n / 10 ^ 6) R S := (mem_filter.mp hS).2
  obtain ⟨hsign, hcover⟩ := hband S hSU
  have hkeep : 2 * F.card < 9 * (F.filter (· ⊆ S)).card := lt_of_not_ge
    (fun h ↦ hSB (mem_filter.mpr ⟨mem_univ _, h⟩))
  apply G.hamiltonian_nearBipartite_sample hlarge (Fintype.card_fin _) A D S hcut hside
    (hfits A (mem_insert_self ..)) (hfits Aᶜ (mem_insert_of_mem (mem_insert_self ..))) _ _ hd hpairs
    hsign (by omega)
  · intro v
    apply hfits _ (mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ ?_)))
    exact mem_image_of_mem X (mem_univ v)
  · intro v
    apply hfits _ (mem_insert_of_mem (mem_insert_of_mem (mem_union_right _ ?_)))
    exact mem_image_of_mem Y (mem_univ v)

end SimpleGraph

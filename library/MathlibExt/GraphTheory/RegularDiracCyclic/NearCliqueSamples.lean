/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.RegularDiracCyclic.SampledCliquePaths
public import MathlibExt.GraphTheory.RegularDiracCyclic.MatchingPairs
import MathlibExt.GraphTheory.RegularDiracCyclic.RetainedPairs
import Mathlib.Tactic.Linarith

/-!
# Cyclic samples in the two-clique case

A cut with two nearly complete sides has a growing crossing matching. Apart from a vanishing
fraction of samples, the size and degree tests pass and at least two matching edges survive.
-/

open Finset
namespace SimpleGraph

/-- For every fixed `r > 0` and all sufficiently large `n`, an `(n + 1)`-regular graph on `2n`
vertices with a near-two-clique cut of edge error budget `b ≤ n² / 100000` has a family of cycle
supports that omits at most a fraction `1/r` of the powerset.

Source: [N. Draganić, P. Keevash and A. Müyesser, *Cyclic subsets in regular Dirac graphs*
(Lemma 2.4)][draganic2025cyclic]. -/
public theorem exists_many_nearClique_samples (r : ℕ) : ∃ N : ℕ, ∀ n ≥ N,
    ∀ G : SimpleGraph (Fin (2 * n)), ∀ [DecidableRel G.Adj], ∀ (b : ℕ) (A : Finset (Fin (2 * n))),
    (∀ v, G.degree v = n + 1) → 100000 * b ≤ n * n → G.IsNearCliqueCut A n b →
    ∃ T : Finset (Finset (Fin (2 * n))), r * (2 ^ (2 * n) - T.card) ≤ 2 ^ (2 * n) ∧
      ∀ S ∈ T, ∃ v, ∃ c : G.Walk v v, c.IsCycle ∧ c.support.toFinset = S := by
  classical
  obtain ⟨N, hN⟩ := eventually_few_halfSizeFailures 5 100 (2 * r) (by decide)
  let t := 486 * (r + 1)
  have hrt : 486 * r ≤ t := by dsimp [t]; omega
  have htmin : 10 ≤ t := by dsimp [t]; omega
  clear_value t
  refine ⟨max N (max 200 (t * t)), ?_⟩
  intro n hn G inst b A hreg hbudget hcut
  have hn' : 200 ≤ n := by omega
  have hFCard := card_add_card_compl A
  rw [Fintype.card_fin] at hFCard
  obtain ⟨F, hF, hd, hedges⟩ := G.exists_crossing_pair_family (Fintype.card_fin _) hreg A
  have hA := hcut.1
  have hgap := hcut.2.1
  have hsmall : 10 * (A.card - n) ≤ n := by
    refine Nat.le_of_mul_le_mul_left (c := n) ?_ (by omega)
    nlinarith only [Nat.mul_le_mul_left 10 hgap, hbudget, Nat.zero_le b]
  have ht : t ≤ n.sqrt := Nat.le_sqrt.mpr (by omega)
  have hn2 : 2 * t ≤ n := by
    exact (Nat.mul_le_mul_right t (show 2 ≤ t by omega)).trans (by omega)
  have hFt : t ≤ F.card := (le_min ht (le_min (by omega) (by omega))).trans hF
  let B := univ.filter fun S : Finset (Fin (2 * n)) ↦ 9 * (F.filter (· ⊆ S)).card ≤ 2 * F.card
  have htwo (E) (he : E ∈ F) : E.card = 2 := by
    obtain ⟨x, _, y, _, hxy, rfl⟩ := hedges E he
    simp [hxy.ne]
  have hbad := card_lower_tail_two_ninths F htwo hd (by rw [Fintype.card_fin]; omega)
  rw [Fintype.card_fin] at hbad
  change F.card * B.card ≤ _ at hbad
  have hB : (2 * r) * B.card ≤ 2 ^ (2 * n) := by
    refine Nat.le_of_mul_le_mul_left (c := 243) ?_ (by decide)
    have h := Nat.mul_le_mul_right B.card (hrt.trans hFt)
    nlinarith only [h, hbad]
  let X := fun v : Fin (2 * n) ↦ G.neighborFinset v ∩ A
  let Y := fun v : Fin (2 * n) ↦ G.neighborFinset v ∩ Aᶜ
  let D := insert A (insert Aᶜ (univ.image X ∪ univ.image Y))
  have hD : D.card ≤ 5 * n := by
    have h₀ := card_insert_le A (insert Aᶜ (univ.image X ∪ univ.image Y))
    have h₁ := card_insert_le Aᶜ (univ.image X ∪ univ.image Y)
    have h₂ := card_union_le (univ.image X) (univ.image Y)
    have hx := card_image_le (s := univ) (f := X)
    have hy := card_image_le (s := univ) (f := Y)
    rw [card_univ, Fintype.card_fin] at hx hy
    dsimp only [D]
    omega
  let U := D.halfSizeSamples (n / 100)
  have hU : (2 * r) * Uᶜ.card ≤ 2 ^ (2 * n) := hN n (by omega) D hD
  refine ⟨U \ B, ?_, ?_⟩
  · have htot := card_add_card_compl (U \ B)
    rw [Fintype.card_finset, Fintype.card_fin] at htot
    have sub : (U \ B)ᶜ ⊆ Uᶜ ∪ B := by intro S; simp; tauto
    have hcard := (card_le_card sub).trans (card_union_le ..)
    have hsum := Nat.mul_le_mul_left r hcard
    rw [Nat.mul_add] at hsum
    have he : 2 ^ (2 * n) - (U \ B).card = (U \ B)ᶜ.card := by omega
    rw [he]
    nlinarith only [hU, hB, hsum]
  · intro S hs
    obtain ⟨hS, hSB⟩ := mem_sdiff.mp hs
    have hf : ∀ Q ∈ D, HalfSizeFits (n / 100) Q S := (mem_filter.mp hS).2
    have hm : 2 ≤ (F.filter (· ⊆ S)).card := by
      have ht' : 10 ≤ F.card := htmin.trans hFt
      by_contra! hnot
      exact hSB (mem_filter.mpr ⟨mem_univ _, by omega⟩)
    apply G.exists_cycle_on_nearClique_sample hn' (Fintype.card_fin _) hreg hbudget
      (Nat.mul_div_le n 100) A S hcut hd hedges hm
    · exact hf _ (mem_insert_self ..)
    · exact hf _ (mem_insert_of_mem (mem_insert_self ..))
    · intro v
      apply hf _ (mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ ?_)))
      exact mem_image_of_mem X (mem_univ v)
    · intro v
      apply hf _ (mem_insert_of_mem (mem_insert_of_mem (mem_union_right _ ?_)))
      exact mem_image_of_mem Y (mem_univ v)

end SimpleGraph

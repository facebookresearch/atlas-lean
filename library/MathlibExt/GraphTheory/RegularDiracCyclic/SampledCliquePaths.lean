/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.RegularDiracCyclic.MissingEdgesPath
public import MathlibExt.GraphTheory.RegularDiracCyclic.JoinCrossings
public import MathlibExt.GraphTheory.RegularDiracCyclic.Classification
import MathlibExt.GraphTheory.RegularDiracCyclic.InducedRectangle
public import MathlibExt.GraphTheory.RegularDiracCyclic.SamplingMoments
import Mathlib.Tactic.Linarith

/-!
# Hamilton paths on sampled near-clique sides

Degree concentration and the inherited missing-edge bound give Hamilton paths on each side.
Two retained crossing edges then close a cycle.
-/

open Finset
namespace SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem missing_half {n b k : ℕ} (hm : Fintype.card V = 2 * n)
    (hreg : ∀ v, G.degree v = n + 1)
    (A : Finset V) (hsize : A.card ≤ n + k) (hk : n * k ≤ 32 * b)
    (hcross : (G.interedges A Aᶜ).card ≤ 24 * b) :
    A.card * A.card - (G.interedges A A).card ≤ 88 * b := by
  have hs : (G.interedges A A).card + (G.interedges A Aᶜ).card = A.card * (n + 1) := by
    rw [G.card_interedges_eq_sum_card_neighbors, G.card_interedges_eq_sum_card_neighbors,
      ← sum_add_distrib]
    simp only [G.neighbor_card_split, hreg, sum_const, nsmul_eq_mul, Nat.cast_id]
  have hu := card_le_univ A
  rw [hm] at hu
  have h₁ := Nat.mul_le_mul_left A.card hsize
  have h₂ := Nat.mul_le_mul_right k hu
  rw [Nat.mul_add] at h₁
  rw [Nat.mul_assoc] at h₂
  rw [Nat.mul_add, Nat.mul_one] at hs
  omega

private theorem degree_induced (X : Finset V) (x : (X : Set V)) :
    (G.induce (X : Set V)).degree x = (G.neighborFinset x.val ∩ X).card := by
  rw [← ncard_neighborSet]
  simpa only [card_map, toFinset_coe, card_neighborFinset_eq_degree, ← ncard_neighborSet]
    using congrArg Finset.card (map_neighborFinset_induce (G := G) (s := (X : Set V)) x)

/-- A sampled side of a near-clique cut is Hamilton-connected if both its cardinality and
its internal degrees are within tolerance of half their original values. -/
public theorem exists_hamiltonian_path_on_sampled_side {n b h : ℕ} (hn : 200 ≤ n)
    (hb : 100000 * b ≤ n * n)
    (hh : 100 * h ≤ n) (A S : Finset V) (hsize : 9 * n ≤ 10 * A.card)
    (hdeg : ∀ v ∈ A, 2 * n ≤ 5 * (G.neighborFinset v ∩ A).card)
    (hmiss : A.card * A.card - (G.interedges A A).card ≤ 88 * b) (hA : HalfSizeFits h A S)
    (hfits : ∀ v, HalfSizeFits h (G.neighborFinset v ∩ A) S) :
    ∀ (a b' : (↑(S ∩ A) : Set V)), a ≠ b' →
      ∃ p : (G.induce (↑(S ∩ A) : Set V)).Walk a b', p.IsHamiltonian := by
  intro a b' hab
  let X := S ∩ A
  let H := G.induce (X : Set V)
  let L := n / 12
  have hX : n ≤ 3 * X.card := by have ht := hA.1; dsimp [X]; omega
  have hL : n ≤ 13 * L := by dsimp [L]; omega
  have hpop := Nat.mul_le_mul hX hL
  have hsXA : X ⊆ A := inter_subset_right
  have hmissing := G.interedges_deficit_mono hsXA hsXA
  let e := Function.Embedding.subtype (fun v : V ↦ v ∈ (X : Set V))
  have him : (univ : Finset ↥(X : Set V)).map e = X := by
    ext v
    simp only [mem_map, mem_univ, true_and]
    exact ⟨fun ⟨x, h⟩ ↦ h ▸ x.property, fun h ↦ ⟨⟨v, h⟩, rfl⟩⟩
  have he := G.card_interedges_induce_map X univ univ
  change (H.interedges univ univ).card = (G.interedges (univ.map e) (univ.map e)).card at he
  rw [him] at he
  have hc (I : Fintype ↥(X : Set V)) : @Fintype.card _ I = X.card := @Fintype.card_coe _ X I
  apply H.exists_hamiltonian_path_of_few_nonedges (L := L) _ _ _ hab
  · rw [hc]
    dsimp [L]
    omega
  · intro v
    have hmem : v.val ∈ A := (mem_inter.mp v.property).2
    have ho := hdeg v.val hmem
    have hf := (hfits v.val).1
    change _ ≤ 2 * (S ∩ (G.neighborFinset v.val ∩ A)).card + h at hf
    have heq : S ∩ (G.neighborFinset v.val ∩ A) = G.neighborFinset v.val ∩ X := by
      ext z
      simp [X]
      tauto
    rw [heq] at hf
    have hd := G.degree_induced X v
    rw [← ncard_neighborSet] at hd
    rw [← H.ncard_neighborSet]
    dsimp only [H, L]
    omega
  · rw [hc, he]
    nlinarith only [hpop, hb, hmiss, hmissing]

/-- In a regular graph with a near-clique partition, any sample satisfying the side and degree
tolerances and retaining two disjoint crossing edges is a cycle support. -/
public theorem exists_cycle_on_nearClique_sample {n b h : ℕ} (hn : 200 ≤ n)
    (hm : Fintype.card V = 2 * n)
    (hreg : ∀ v, G.degree v = n + 1) (hbudget : 100000 * b ≤ n * n) (hh : 100 * h ≤ n)
    (A S : Finset V) (hcut : G.IsNearCliqueCut A n b) {F : Finset (Finset V)}
    (hdis : (F : Set (Finset V)).PairwiseDisjoint id)
    (hedges : ∀ E ∈ F, ∃ x ∈ A, ∃ y ∈ Aᶜ, G.Adj x y ∧ E = {x, y})
    (hmany : 2 ≤ (F.filter (· ⊆ S)).card)
    (hA : HalfSizeFits h A S) (hB : HalfSizeFits h Aᶜ S)
    (hfa : ∀ v, HalfSizeFits h (G.neighborFinset v ∩ A) S)
    (hfb : ∀ v, HalfSizeFits h (G.neighborFinset v ∩ Aᶜ) S) :
    ∃ v : V, ∃ c : G.Walk v v, c.IsCycle ∧ c.support.toFinset = S := by
  obtain ⟨ha, hcost, hcross, hlo, hhi⟩ := hcut
  let k := A.card - n
  have hk : n * k ≤ 32 * b := hcost
  have hk' : 10 * k ≤ n := by
    refine Nat.le_of_mul_le_mul_left (c := n) ?_ (by omega)
    have hmul := Nat.mul_le_mul_left 10 hk
    nlinarith only [hmul, hbudget, Nat.zero_le b]
  have hsize : A.card = n + k := by dsimp [k]; omega
  have hc := card_add_card_compl A
  rw [hm] at hc
  have hsym := G.symm
  have he : (G.interedges Aᶜ A).card = (G.interedges A Aᶜ).card := Rel.card_interedges_comm ..
  have hcross' : (G.interedges Aᶜ Aᶜᶜ).card ≤ 24 * b := by rwa [compl_compl, he]
  have hcard := hA.1
  have hsmall : (S ∩ A).card ≤ S.card := card_le_card inter_subset_left
  apply G.cycle_on_sample_of_retained_crossings A S (by omega) hdis hedges hmany
  · apply G.exists_hamiltonian_path_on_sampled_side hn hbudget hh A S (by omega) hlo _ hA hfa
    exact G.missing_half hm hreg A hsize.le hk hcross
  · apply G.exists_hamiltonian_path_on_sampled_side hn hbudget hh Aᶜ S (by omega) hhi _ hB hfb
    exact G.missing_half hm hreg Aᶜ (by omega) hk hcross'

end SimpleGraph

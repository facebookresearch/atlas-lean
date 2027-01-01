/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.RegularDiracCyclic.JoinPaths
import Mathlib.Combinatorics.SimpleGraph.Matching

/-!
# Joining retained crossing pairs

Any two retained pairs of a crossing matching select distinct endpoints for Hamilton paths
on the sampled sides.
-/

open Finset
namespace SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

/-- Two retained disjoint crossing edges close a cycle spanning a sample of a near-clique
partition whenever the two sampled sides have a Hamilton path between any prescribed endpoints. -/
public theorem cycle_on_sample_of_retained_crossings (A S : Finset V) (hs : 3 ≤ S.card)
    {F : Finset (Finset V)} (hdis : (F : Set (Finset V)).PairwiseDisjoint id)
    (hedges : ∀ E ∈ F, ∃ x ∈ A, ∃ y ∈ Aᶜ, G.Adj x y ∧ E = {x, y})
    (hmany : 2 ≤ (F.filter (· ⊆ S)).card)
    (hA : ∀ (a b : (↑(S ∩ A) : Set V)), a ≠ b →
      ∃ p : (G.induce (↑(S ∩ A) : Set V)).Walk a b, p.IsHamiltonian)
    (hB : ∀ (a b : (↑(S ∩ Aᶜ) : Set V)), a ≠ b →
      ∃ p : (G.induce (↑(S ∩ Aᶜ) : Set V)).Walk a b, p.IsHamiltonian) :
    ∃ v : V, ∃ c : G.Walk v v, c.IsCycle ∧ c.support.toFinset = S := by
  obtain ⟨E, hE⟩ := card_pos.mp (show 0 < (F.filter (· ⊆ S)).card by omega)
  obtain ⟨D, hD, hne⟩ := exists_mem_ne hmany E
  obtain ⟨hEF, hES⟩ := mem_filter.mp hE
  obtain ⟨hDF, hDS⟩ := mem_filter.mp hD
  have hd : Disjoint D E := hdis hDF hEF hne
  obtain ⟨x, hx, y, hy, hxy, he⟩ := hedges E hEF
  obtain ⟨z, hz, w, hw, hzw, hf⟩ := hedges D hDF
  subst E
  subst D
  have x' : x ∈ S ∩ A := mem_inter.mpr ⟨hES (mem_insert_self ..), hx⟩
  have y' : y ∈ S ∩ Aᶜ := mem_inter.mpr ⟨hES (by simp), hy⟩
  have z' : z ∈ S ∩ A := mem_inter.mpr ⟨hDS (mem_insert_self ..), hz⟩
  have w' : w ∈ S ∩ Aᶜ := mem_inter.mpr ⟨hDS (by simp), hw⟩
  have hzx : z ≠ x := fun e ↦
    Finset.disjoint_left.mp hd (mem_insert_self ..) (e.symm ▸ mem_insert_self ..)
  have hwy : w ≠ y := fun e ↦
    Finset.disjoint_left.mp hd (by simp : w ∈ {z, w}) (e.symm ▸ (by simp : y ∈ {x, y}))
  obtain ⟨p, hp⟩ := hA ⟨x, x'⟩ ⟨z, z'⟩ (fun eq ↦ hzx (congrArg Subtype.val eq).symm)
  obtain ⟨q, hq⟩ := hB ⟨w, w'⟩ ⟨y, y'⟩ (fun eq ↦ hwy (congrArg Subtype.val eq))
  have hun : (S ∩ A) ∪ (S ∩ Aᶜ) = S := by ext t; simp only [mem_union, mem_inter, mem_compl]; tauto
  have hdAB : Disjoint (S ∩ A) (S ∩ Aᶜ) :=
    disjoint_compl_right.mono inter_subset_right inter_subset_right
  obtain ⟨v, c, hc, hset⟩ := G.exists_cycle_of_joined_paths hdAB (hun.symm ▸ hs) hp hq hzw hxy.symm
  exact ⟨v, c, hc, hset.trans hun⟩

end SimpleGraph

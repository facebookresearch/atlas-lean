/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.RegularDiracCyclic.InternalMatchingSize
import MathlibExt.GraphTheory.RegularDiracCyclic.CenteredExcess
import MathlibExt.GraphTheory.RegularDiracCyclic.CutExcess
public import MathlibExt.GraphTheory.RegularDiracCyclic.Classification

/-!
# A positive fraction of absorbable imbalances

Choose the internal matching before sampling. On a binomial window of mass at least one
twenty-fifth, the excess of its side lies between zero and two ninths of its size.
-/

namespace SimpleGraph
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- In a nearly balanced cut of a regular graph choose a side and a fixed internal matching,
and a positive-proportion band of samples in which that side is larger. Every sample in the
band has excess at most two ninths of the matching size. -/
public theorem exists_imbalance_band {n : ℕ} (hm : Fintype.card V = 2 * n) (hn : 10 ^ 12 ≤ n)
    (hreg : ∀ v, G.degree v = n + 1) (A : Finset V)
    (hcut : G.IsNearBipartiteCut A n (n * n / 10 ^ 12) (n / 10000)) :
    ∃ D : Finset V, (D = A ∨ D = Aᶜ) ∧ ∃ F : Finset (Finset V), 50000 ≤ F.card ∧
      (F : Set (Finset V)).PairwiseDisjoint id ∧ (∀ E ∈ F, E ⊆ D ∧ ∃ x y, G.Adj x y ∧ E = {x, y}) ∧
      ∃ U : Finset (Finset V), 2 ^ (2 * n) ≤ 25 * U.card ∧ ∀ S ∈ U,
        (S ∩ Dᶜ).card ≤ (S ∩ D).card ∧ 9 * ((S ∩ D).card - (S ∩ Dᶜ).card) ≤ 2 * F.card := by
  classical
  let k := A.card - n
  have hA := hcut.1
  have hsize : A.card = n + k := by dsimp [k]; omega
  have hc := card_add_card_compl A
  rw [hm, hsize] at hc
  have hs : 1000000 ≤ n.sqrt := Nat.le_sqrt.mpr (by omega)
  by_cases hsmall : 1000 * k ≤ n.sqrt
  · obtain ⟨D, hD, F, hf, hd, hp⟩ := G.almost_balanced_internal_pairs hm hreg A hsize
    have hbig : 50000 ≤ F.card := by omega
    have hdif : 20 * ((D.card - n) + (n - D.card)) ≤ n.sqrt := by rcases hD with rfl | rfl <;> omega
    refine ⟨D, hD, F, hbig, hd, hp, _, card_small_cut_excess (by omega) hm D hdif, ?_⟩
    intro S hSU
    obtain ⟨h₁, h₂⟩ := (mem_filter.mp hSU).2
    exact ⟨h₁, by omega⟩
  · have hpos : n < A.card := by omega
    obtain ⟨F, hf, hd, hp⟩ := G.large_internal_pair_family (by omega) hm hreg A hsize
      (Nat.mul_div_le n 10000) (hcut.2.2.2.2.2 hpos)
    refine ⟨A, Or.inl rfl, F, by omega, hd, hp, _,
      card_centered_cut_excess (by omega) hm A hsize, ?_⟩
    intro S hSU
    obtain ⟨h₁, h₂⟩ := (mem_filter.mp hSU).2
    exact ⟨by omega, by omega⟩

end SimpleGraph

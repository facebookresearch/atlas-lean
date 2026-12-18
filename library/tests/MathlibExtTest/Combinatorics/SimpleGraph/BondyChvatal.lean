/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.BondyChvatal
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fin.Tuple.Sort

open SimpleGraph Finset Relation

-- A graph on six vertices with sorted degrees (2,2,3,4,4,5). The edge 0--2 starts with
-- degree sum five, but becomes eligible after adding 0--4 at equality.
private def arc (i j : Fin 6) : Prop := j = 5 ∨
  (j = 3 ∧ (i = 0 ∨ i = 2)) ∨ (j = 4 ∧ (i = 1 ∨ i = 2 ∨ i = 3))

private instance (i j : Fin 6) : Decidable (arc i j) := by unfold arc; infer_instance

private abbrev six := SimpleGraph.fromRel arc

private lemma degrees (i : Fin 6) : six.degree i = ![2, 2, 3, 4, 4, 5] i := by
  revert i; simp only [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]; decide +kernel

example : ¬ six.Adj 0 2 ∧ six.degree 0 + six.degree 2 < 6 ∧
    BondyChvatalStep six (six ⊔ edge 0 4) ∧
    BondyChvatalStep (six ⊔ edge 0 4) (six ⊔ edge 0 4 ⊔ edge 0 2) := by
  refine ⟨by decide, by rw [degrees, degrees]; decide, ⟨0, 4, by decide, by decide, ?_, rfl⟩,
    ⟨0, 2, by decide, by simp only [sup_adj, edge_adj]; decide, ?_, rfl⟩⟩
  · rw [Fintype.card_fin, ncard_neighborSet, ncard_neighborSet, degrees, degrees]; decide
  · simp only [Fintype.card_fin, ncard_neighborSet, ← card_neighborFinset_eq_degree,
      neighborFinset_eq_filter, sup_adj, edge_adj]; decide +kernel

-- Chvátal applies although the original Ore hypothesis fails at 0--2.
example : six.bondyChvatalClosure = ⊤ ∧ six.IsHamiltonian := by
  have sorted : Monotone (fun i => six.degree i) := by
    simp_rw [degrees]; exact (by decide : ∀ a b : Fin 6, a ≤ b →
      (![2, 2, 3, 4, 4, 5] a : ℕ) ≤ ![2, 2, 3, 4, 4, 5] b)
  have cond (k : ℕ) (pos : 0 < k) (half : 2 * k < 6) :
      six.degree ⟨k - 1, by omega⟩ ≤ k → 6 - k ≤ six.degree ⟨6 - k - 1, by omega⟩ := by
    rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl <;> rw [degrees, degrees] <;> decide +revert
  exact ⟨bondyChvatalClosure_eq_top_of_degree_sequence (by decide) six sorted cond,
    isHamiltonian_of_chvatal_degree_sequence (by decide) six sorted cond⟩

-- Complete closure is sufficient, not necessary. Every cycle of length at least five is
-- already terminal: each endpoint has degree two, yet the cycle is Hamiltonian.
example (k : ℕ) : (cycleGraph (k + 5)).bondyChvatalClosure = cycleGraph (k + 5) ∧
    (cycleGraph (k + 5)).bondyChvatalClosure ≠ ⊤ ∧ (cycleGraph (k + 5)).IsHamiltonian := by
  have fixed : (cycleGraph (k + 5)).bondyChvatalClosure = cycleGraph (k + 5) := by
    apply Eq.symm (((bondyChvatalClosure_terminal _).2 _ .refl).mp ?_)
    rintro _ ⟨a, b, _, _, ge, _⟩
    simp only [Fintype.card_fin, ncard_neighborSet, cycleGraph_degree_three_le] at ge
    omega
  refine ⟨fixed, ?_, isHamiltonian_cycleGraph (by omega)⟩
  rw [fixed]; intro complete
  have d := congrArg (fun G : SimpleGraph (Fin (k + 5)) => (G.neighborSet 0).ncard) complete
  simp only [ncard_neighborSet, cycleGraph_degree_three_le, IsRegularOfDegree.top.degree_eq,
    Fintype.card_fin] at d
  omega

-- Use the criterion without requiring the original labels to be in degree order.
example {n : ℕ} (hn : 3 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (h : ∀ (k : ℕ) (_pos : 0 < k) (_half : 2 * k < n),
      let d : Fin n → ℕ := (fun i : Fin n => G.degree i) ∘
        Tuple.sort (fun i : Fin n => G.degree i)
      d ⟨k - 1, by omega⟩ ≤ k → n - k ≤ d ⟨n - k - 1, by omega⟩) : G.IsHamiltonian := by
  classical
  let e := Tuple.sort (fun i : Fin n => G.degree i)
  let H := G.comap e
  let iso := SimpleGraph.Iso.comap e G
  have deg (i : Fin n) : H.degree i = G.degree (e i) := (iso.degree_eq i).symm
  have ord : Monotone (fun i : Fin n => H.degree i) := by
    intro i j hij
    change H.degree i ≤ H.degree j
    rw [deg, deg]; exact (Tuple.monotone_sort (fun i : Fin n => G.degree i)) hij
  have hh : H.IsHamiltonian := isHamiltonian_of_chvatal_degree_sequence hn H ord (by
    intro k hk hh low
    rw [deg] at low ⊢
    exact h k hk hh low)
  have : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp
    (by simpa using (show 1 < n by omega))
  obtain ⟨q, hq⟩ := hh.exists_isHamiltonianCycle (⟨0, by omega⟩ : Fin n)
  exact (hq.map (f := iso.toHom) iso.bijective).isHamiltonian

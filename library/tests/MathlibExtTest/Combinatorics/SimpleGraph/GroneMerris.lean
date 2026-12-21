/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.GroneMerris

open Finset

-- The headline excludes k = 0, and includes the full-length prefix.
example {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hn : 1 ≤ Fintype.card V) :
    (∑ i : Fin (Fintype.card V), (G.isHermitian_lapMatrix ℝ).eigenvalues₀ i) ≤
      ∑ i : Fin (Fintype.card V), ((univ.filter fun v : V => i.val + 1 ≤ G.degree v).card : ℝ) := by
  simpa only [Fin.is_lt, filter_true] using
    (G.laplacian_spectrum_majorized).1 (Fintype.card V) hn le_rfl

-- The one-based prefix still makes sense for an empty vertex type.
example (G : SimpleGraph (Fin 0)) [DecidableRel G.Adj] :
    (∑ i : Fin (Fintype.card (Fin 0)) with i.val < 0,
      (G.isHermitian_lapMatrix ℝ).eigenvalues₀ i) ≤
      ∑ j ∈ Icc 1 0, ((univ.filter fun v : Fin 0 => j ≤ G.degree v).card : ℝ) :=
  (G.laplacian_spectrum_majorized_one_based).1 0 (Nat.zero_le _)

-- K₃ has one-based conjugate degrees 3, 3, 0, so the total is 6.
example :
    (∑ i : Fin (Fintype.card (Fin 3)),
      ((⊤ : SimpleGraph (Fin 3)).isHermitian_lapMatrix ℝ).eigenvalues₀ i) = 6 := by
  have h := ((⊤ : SimpleGraph (Fin 3)).laplacian_spectrum_majorized_one_based).2
  have hsum : (∑ j ∈ Icc 1 (Fintype.card (Fin 3)),
      (univ.filter fun v : Fin 3 => j ≤ (⊤ : SimpleGraph (Fin 3)).degree v).card) = 6 := by
    decide
  rw [h, ← Nat.cast_sum, hsum]
  norm_num

-- An isolated vertex distinguishes the first threshold from the zero threshold.
private abbrev edgeWithIsolate : SimpleGraph (Fin 3) where
  Adj a b := a ≠ b ∧ a.val < 2 ∧ b.val < 2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private instance : DecidableRel edgeWithIsolate.Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ a.val < 2 ∧ b.val < 2))

example :
    (∑ i : Fin (Fintype.card (Fin 3)) with i.val < 1,
      (edgeWithIsolate.isHermitian_lapMatrix ℝ).eigenvalues₀ i) ≤ 2 := by
  have h := (edgeWithIsolate.laplacian_spectrum_majorized).1 1 (by decide) (by decide)
  have hsum : (∑ i : Fin (Fintype.card (Fin 3)) with i.val < 1,
      (univ.filter fun v : Fin 3 => i.val + 1 ≤ edgeWithIsolate.degree v).card) = 2 := by
    decide
  rw [← Nat.cast_sum, hsum] at h
  exact h

example :
    (univ.filter fun v : Fin 3 => 0 ≤ edgeWithIsolate.degree v).card ≠
      (univ.filter fun v : Fin 3 => 1 ≤ edgeWithIsolate.degree v).card := by
  decide

-- These applications would succeed if either prefix guard were lost.
example (G : SimpleGraph (Fin 3)) [DecidableRel G.Adj] : True := by
  have hzero : 0 ≤ Fintype.card (Fin 3) := Nat.zero_le _
  fail_if_success
    have := (G.laplacian_spectrum_majorized).1 0 hzero
  fail_if_success
    have : (∑ i : Fin (Fintype.card (Fin 3)) with i.val < 4,
        (G.isHermitian_lapMatrix ℝ).eigenvalues₀ i) ≤
        ∑ j ∈ Icc 1 4, ((univ.filter fun v : Fin 3 => j ≤ G.degree v).card : ℝ) := by
      first
      | exact (G.laplacian_spectrum_majorized_one_based).1 4
      | exact (G.laplacian_spectrum_majorized_one_based).1 4 (by decide)
  trivial

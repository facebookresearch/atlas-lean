/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GraphTheory.ColouringTournamentsOWR4791Problem014NearLinearTransitiveSubsetsHolds

/-!
# Tests for near-linear transitive subsets of tournaments

The tournament `Δ(T₂, T₂, T₂)` contains itself. The directed three-cycle and the transitive
tournaments do not contain it, and the theorem supplies one constant for all of them.

Source: P. Seymour (joint work with E. Berger, K. Choromanski, M. Chudnovsky, J. Fox, M. Loebl, A.
Scott and S. Thomassé), Colouring tournaments, in Combinatorics, Oberwolfach Reports 8 (2011), no.
1, pp. 25-28, statements 7 and 8, pp. 27-28, DOI 10.4171/OWR/2011/01.
-/

public section

namespace MathlibExtTest.GraphTheory
namespace ColouringTournamentsOWR4791Problem014NearLinearTransitiveSubsetsHolds

open MathlibExt.GraphTheory.ColouringTournamentsOWR4791Problem014Wanted

example : deltaT2T2T2.Adj (0, 0) (0, 1) ∧ deltaT2T2T2.Adj (0, 1) (1, 0) ∧
    deltaT2T2T2.Adj (2, 1) (0, 0) ∧ ¬ deltaT2T2T2.Adj (0, 0) (2, 1) := by
  simp only [deltaT2T2T2]
  decide

example : IsTournament deltaT2T2T2 := by
  constructor <;> simp only [deltaT2T2T2] <;> decide

example : Contains deltaT2T2T2 deltaT2T2T2 := ⟨id, Function.injective_id, fun _ _ => Iff.rfl⟩

private def triangle : Digraph (Fin 3) where
  Adj u v := v = u + 1

private theorem triangle_tournament : IsTournament triangle := by
  constructor <;> simp only [triangle] <;> decide

private theorem triangle_free : ¬ Contains triangle deltaT2T2T2 := by
  rintro ⟨φ, hφ, -⟩
  simpa using Fintype.card_le_of_injective φ hφ

private def ordered (n : ℕ) : Digraph (Fin n) where
  Adj u v := u < v

private theorem ordered_tournament (n : ℕ) : IsTournament (ordered n) :=
  ⟨fun v => lt_irrefl v, fun _ _ huv => ⟨fun h => h.not_gt, fun h => (not_lt.1 h).lt_of_ne huv⟩⟩

private theorem ordered_free (n : ℕ) : ¬ Contains (ordered n) deltaT2T2T2 := by
  rintro ⟨φ, -, hφ⟩
  have h₁ : φ (0, 0) < φ (1, 0) := (hφ _ _).1 (.inr rfl)
  have h₂ : φ (1, 0) < φ (2, 0) := (hφ _ _).1 (.inr rfl)
  have h₃ : φ (2, 0) < φ (0, 0) := (hφ _ _).1 (.inr rfl)
  exact lt_irrefl _ (h₁.trans (h₂.trans h₃))

example : ∃ c : ℝ, 0 < c ∧
    (∃ X : Finset (Fin 3), IsTransitiveSet triangle (X : Set (Fin 3)) ∧
      c * (3 : ℝ) ^ (1 - 1 / 2 : ℝ) ≤ X.card) ∧
    ∀ n : ℕ, ∃ X : Finset (Fin (n + 1)), IsTransitiveSet (ordered (n + 1)) (X : Set (Fin (n + 1))) ∧
      c * ((n + 1 : ℕ) : ℝ) ^ (1 - 1 / 2 : ℝ) ≤ X.card := by
  obtain ⟨c, hc, h⟩ := nearLinearTransitiveSubsets_holds (1 / 2) (by norm_num)
  refine ⟨c, hc, ?_, fun n => ?_⟩
  · simpa only [Fintype.card_fin, Nat.cast_ofNat] using
      h (Fin 3) triangle triangle_tournament triangle_free
  · simpa only [Fintype.card_fin] using
      h (Fin (n + 1)) (ordered (n + 1)) (ordered_tournament _) (ordered_free _)

end ColouringTournamentsOWR4791Problem014NearLinearTransitiveSubsetsHolds
end MathlibExtTest.GraphTheory

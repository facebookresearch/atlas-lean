/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.LGraphSuppressor
import Domains.Biology.Ecology.MoranPhaseTransition

/-!
# ℓ-graphs suppress selection relative to the complete graph

The well-mixed population of size `N` is the birth-death Moran process on the complete graph `K_N`.
`lGraph_suppressor` compares the ℓ-graphs `ℓ_6`, `ℓ_8` and `ℓ_10` with the formula
`(1 - r⁻¹) / (1 - r⁻¹ ^ N)`; this module compares them with the process on `K_N` itself, neutral
mutants included.

## Main results

* `lGraph_suppressor_completeGraph`: for `n = 2, 3, 4`, `N = 2n + 2` and `r > 0`, a single mutant of
  fitness `r` placed at a uniformly random vertex fixes on `ℓ_N` with smaller probability than on
  `K_N` if `r > 1` and with larger probability if `r < 1`; if `r = 1`, both probabilities are
  `1 / N`. For `r ≠ 1` the probability on the complete graph on `M ≥ 1` vertices is
  `(1 - r⁻¹) / (1 - r⁻¹ ^ M)`, by the isothermal theorem `average_fixation_eq_moranFixation`.

## References

* [F. Alcalde Cuesta, P. González Sequeiros and Á. Lozano Rojo, *Suppressors of selection*
  (Introduction, Eq. (1); Results; Methods, Eqs. (4)–(7))][alcaldecuesta2017suppressors].
-/

@[expose] public section

open Finset

namespace Domains.Biology.Ecology.LGraphSuppressor

open BirthDeathMoran
open WantedExt.Biology.Ecology.IsothermalTheoremWanted (moranFixation IsFixationFunction
  average_fixation_eq_moranFixation)

-- The offspring of an individual on `K_N` replaces each other individual with the same probability,
-- so the dispersal matrix of `K_N` is doubly stochastic and the isothermal theorem applies.
private theorem fixationProb_completeGraph {N : ℕ} (hN : 0 < N) {r : ℝ} (hr : 0 < r)
    (hr1 : r ≠ 1) :
    fixationProb (⊤ : SimpleGraph (Fin N)) (fun _ => r) (fun _ => 1) = moranFixation r N := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have ha (_ : Fin N) : 0 < r := hr
  have hb (_ : Fin N) : (0 : ℝ) < 1 := one_pos
  let W : Matrix (Fin N) (Fin N) ℝ := Matrix.of (dispersal ⊤)
  have hsymm (i j : Fin N) : W i j = W j i := by
    simp [W, dispersal, eq_comm]
  have hirr (i j : Fin N) : ∃ k : ℕ, 0 < (W ^ k) i j := by
    rcases eq_or_ne i j with rfl | hij
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simpa [W] using dispersal_pos_of_adj ((SimpleGraph.top_adj i j).2 hij)⟩
  have hfix : IsFixationFunction r W (fixationProbFrom ⊤ (fun _ => r) (fun _ => 1)) :=
    ⟨fixationProbFrom_empty ha hb, fixationProbFrom_univ ha hb, fun S _ _ =>
      (fixationProbFrom_eq_sum ha hb S).trans (sum_transitionMatrix_mul _ _ _ S _)⟩
  have h := average_fixation_eq_moranFixation hN r hr hr1 W dispersal_nonneg sum_dispersal
    (fun j => (sum_congr rfl fun i _ => hsymm i j).trans (sum_dispersal j)) hirr _ hfix
  rwa [fixationProb, Fintype.card_fin]

/-- **ℓ-graphs suppress selection relative to the complete graph.** Let `n ∈ {2, 3, 4}`, so that
`lGraph n` is one of the ℓ-graphs `ℓ_6`, `ℓ_8`, `ℓ_10` on `N = 2n + 2` vertices, and let `K_N` be
the complete graph on `N` vertices. In the birth-death Moran process on a finite simple graph `G`,
mutants have fitness `r > 0` and residents fitness `1`; in each step an individual is chosen to
reproduce with probability proportional to its fitness, and its offspring replaces a uniformly
random neighbour. Write `Φ_G(r)` for the probability that a single mutant, placed at a uniformly
random vertex, takes over `G` (`BirthDeathMoran.fixationProb`). Then, for every `r > 0`:

1. (the well-mixed population) if `r ≠ 1`, then `Φ_{K_M}(r) = (1 - r⁻¹) / (1 - r⁻¹ ^ M)` for every
   `M ≥ 1`;
2. (advantageous mutants) if `r > 1`, then `Φ_{ℓ_N}(r) < Φ_{K_N}(r)`;
3. (disadvantageous mutants) if `r < 1`, then `Φ_{K_N}(r) < Φ_{ℓ_N}(r)`;
4. (neutral mutants) `Φ_{ℓ_N}(1) = 1 / N` and `Φ_{K_N}(1) = 1 / N`.

Source: [F. Alcalde Cuesta, P. González Sequeiros and Á. Lozano Rojo, *Suppressors of selection*
(Introduction, Eq. (1); Results; Methods, Eqs. (4)–(7))][alcaldecuesta2017suppressors]. -/
theorem lGraph_suppressor_completeGraph {n : ℕ} (hn : n = 2 ∨ n = 3 ∨ n = 4) {r : ℝ}
    (hr : 0 < r) :
    (r ≠ 1 → ∀ M : ℕ, 0 < M →
      fixationProb (⊤ : SimpleGraph (Fin M)) (fun _ => r) (fun _ => 1) = moranFixation r M) ∧
    (1 < r → fixationProb (lGraph n) (fun _ => r) (fun _ => 1) <
      fixationProb (⊤ : SimpleGraph (Fin (2 * n + 2))) (fun _ => r) (fun _ => 1)) ∧
    (r < 1 → fixationProb (⊤ : SimpleGraph (Fin (2 * n + 2))) (fun _ => r) (fun _ => 1) <
      fixationProb (lGraph n) (fun _ => r) (fun _ => 1)) ∧
    fixationProb (lGraph n) (fun _ => 1) (fun _ => 1) = 1 / (2 * n + 2) ∧
    fixationProb (⊤ : SimpleGraph (Fin (2 * n + 2))) (fun _ => 1) (fun _ => 1) =
      1 / (2 * n + 2) := by
  have hK (hr1 : r ≠ 1) (M : ℕ) (hM : 0 < M) := fixationProb_completeGraph hM hr hr1
  obtain ⟨hgt, hlt⟩ := lGraph_suppressor hn hr
  refine ⟨hK, fun h1 => ?_, fun h1 => ?_, ?_, ?_⟩
  · rw [hK h1.ne' _ (by omega)]
    exact hgt h1
  · rw [hK h1.ne _ (by omega)]
    exact hlt h1
  · rw [MoranPhaseTransition.fixationProb_one (connected_lGraph (by omega))]
    simp
  · rw [MoranPhaseTransition.fixationProb_one SimpleGraph.connected_top]
    simp

end Domains.Biology.Ecology.LGraphSuppressor

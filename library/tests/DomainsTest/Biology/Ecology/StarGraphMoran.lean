/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.StarGraphMoran
import Mathlib.Tactic.NormNum

/-!
# Tests for the fixation probability on the star graph

* The constants and the star formula: on `S_3` with `r = 2`, `h_c = 5/8` and `h_l = 2/5`, and the
  formula gives `7/12`; on `S_4` with `r = 3/2` it gives `253/567 ≈ 0.4462`.
* On `S_3` with `r = 2`, a mutant on a leaf fixes with probability `2/3` and one on the centre
  with probability `5/12`: `(2 · 2/3 + 5/12) / 3 = 7/12`, more than `ρ(2, K_3) = 4/7`.
* The star with one vertex: the single mutant has fixed already, and the formula gives `1`.
* The star with two vertices is the clique `K_2`, with `ρ(r, S_2) = r / (1 + r)` for `r > 0`.
* The neutral case on the star with five vertices, centred at `2`: `ρ(1, S_5) = 1/5`.
* Large stars and cliques with `r = 2`: `ρ(2, S_N) → 1 - 2⁻² = 3/4` and `ρ(2, K_N) → 1/2` as
  `N → ∞`, and `ρ(2, S_N) / ((1 - 2⁻²) / (1 - 2^{-2N})) → 1`.
-/

namespace DomainsTest.Biology.Ecology.StarGraphMoran

open Finset Filter Topology Domains.Biology.Ecology.StarGraphMoran
open Domains.Biology.Ecology.BirthDeathMoran (fixationProb fixationProbFrom)
open MathlibExt.Biology.PopulationGenetics.Moran (moranFixation)
open SimpleGraph (starGraph)

/-! ### The constants and the formula -/

example : hCentre 2 3 = 5 / 8 := by norm_num [hCentre]

example : hLeaf 2 3 = 2 / 5 := by norm_num [hLeaf]

example : starFormula 2 3 = 7 / 12 := by norm_num [starFormula, hCentre, hLeaf]

example : starFormula (3 / 2) 4 = 253 / 567 := by norm_num [starFormula, hCentre, hLeaf]

/-! ### The star with three vertices -/

-- The leaf and centre terms on `S_3` with `r = 2`.
example : fixationProbFrom (starGraph (0 : Fin 3)) (fun _ => 2) (fun _ => 1) {1} = 2 / 3 := by
  rw [((fixationProb_starGraph (0 : Fin 3) two_pos).2.1 (by norm_num)).2.1 1 (by decide),
    Fintype.card_fin]
  norm_num [hCentre, hLeaf]

example : fixationProbFrom (starGraph (0 : Fin 3)) (fun _ => 2) (fun _ => 1) {0} = 5 / 12 := by
  rw [((fixationProb_starGraph (0 : Fin 3) two_pos).2.1 (by norm_num)).2.2.1, Fintype.card_fin]
  norm_num [hCentre, hLeaf]

-- `ρ(2, S_3) = 7/12 > 4/7 = ρ(2, K_3)`.
example : fixationProb (⊤ : SimpleGraph (Fin 3)) (fun _ => 2) (fun _ => 1) <
    fixationProb (starGraph (0 : Fin 3)) (fun _ => 2) (fun _ => 1) := by
  obtain ⟨hS, hK, hlt⟩ := (fixationProb_starGraph (0 : Fin 3) two_pos).2.2.2.2.2.2.2.2
    (Fintype.card_fin 3)
  rw [hS, hK]
  exact hlt

/-! ### Small and neutral cases -/

-- The star with one vertex.
example : fixationProb (starGraph (0 : Fin 1)) (fun _ => 2) (fun _ => 1) = 1 := by
  rw [((fixationProb_starGraph (0 : Fin 1) two_pos).2.1 (by norm_num)).2.2.2, Fintype.card_fin]
  norm_num [starFormula, hCentre, hLeaf]

-- The star with two vertices is `K_2`, and `ρ(r, S_2) = r / (1 + r)` for `r > 0`.
example (r : ℝ) (hr : 0 < r) :
    fixationProb (starGraph (0 : Fin 2)) (fun _ => r) (fun _ => 1) = r / (1 + r) := by
  have h := fixationProb_starGraph (0 : Fin 2) hr
  rw [(h.2.2.2.2.2.2.2.1 (Fintype.card_fin 2)).2, h.1.1, Fintype.card_fin, moranFixation]
  split_ifs with hr1
  · subst hr1
    norm_num
  · have h1 : 1 - r⁻¹ ≠ 0 := by
      rw [sub_ne_zero, ne_comm, Ne, inv_eq_one]
      exact hr1
    have h2 : r ≠ 0 := hr.ne'
    have h3 : 1 + r ≠ 0 := by positivity
    rw [pow_one, show 1 - r⁻¹ ^ 2 = (1 - r⁻¹) * (1 + r⁻¹) by ring, div_mul_cancel_left₀ h1]
    field_simp
    ring

-- The neutral case on the star with five vertices.
example : fixationProb (starGraph (2 : Fin 5)) (fun _ => 1) (fun _ => 1) = 1 / 5 := by
  rw [((fixationProb_starGraph (2 : Fin 5) one_pos).2.2.1 rfl).2.2, Fintype.card_fin]
  norm_num

/-! ### Large populations -/

-- With `r = 2`, the fixation probability on the star with `M + 1` vertices tends to `3/4` as
-- `M → ∞`, and that on the clique to `1/2`.
example : Tendsto (fun M : ℕ => fixationProb (starGraph (0 : Fin (M + 1))) (fun _ => 2)
    (fun _ => 1)) atTop (𝓝 (3 / 4)) := by
  have h := ((fixationProb_starGraph (0 : Fin 1) two_pos).2.2.2.2.1 one_lt_two).2.2.1
  norm_num at h
  exact h

example : Tendsto (fun M : ℕ => fixationProb (⊤ : SimpleGraph (Fin (M + 1))) (fun _ => 2)
    (fun _ => 1)) atTop (𝓝 (1 / 2)) := by
  have h := ((fixationProb_starGraph (0 : Fin 1) two_pos).2.2.2.2.1 one_lt_two).2.2.2.1
  norm_num at h
  exact h

-- With `r = 2`, the ratio of the fixation probability on the star with `M + 1` vertices to
-- `(1 - 2⁻²) / (1 - 2^{-2(M + 1)})` tends to `1`.
example : Tendsto (fun M : ℕ => fixationProb (starGraph (0 : Fin (M + 1))) (fun _ => 2)
    (fun _ => 1) / ((1 - 2⁻¹ ^ 2) / (1 - 2⁻¹ ^ (2 * (M + 1))))) atTop (𝓝 1) :=
  ((fixationProb_starGraph (0 : Fin 1) two_pos).2.2.2.2.1 one_lt_two).1

end DomainsTest.Biology.Ecology.StarGraphMoran

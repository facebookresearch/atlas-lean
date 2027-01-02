/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.Admixture.Profile
import Mathlib.Tactic.Linarith

/-! # Tests for qpGraph profiles -/

open Matrix MathlibExt.Biology.PopulationGenetics.QpGraph

namespace MathlibExtTest.Biology.PopulationGenetics.Admixture.Profile

private abbrev OneEdge := Matrix (Fin 1) (Fin 1) ℝ

private def design (_ : Unit) : OneEdge := 1

-- At Q = −1 the score at length y + 1 exceeds y for every y.
private theorem unbounded : profileScore (scoreS1 (-1 : OneEdge) 0) design Set.univ () = ⊤ := by
  apply (EReal.eq_top_iff_forall_lt _).mpr
  intro y
  refine lt_of_lt_of_le ?_ (le_biSup (fun l => (scoreS1 (-1 : OneEdge) 0
    (design () *ᵥ l) : EReal)) (Set.mem_univ (fun _ => y + 1)))
  have hi : (-1 : OneEdge)⁻¹ = -1 := Matrix.inv_eq_left_inv (by simp)
  rw [EReal.coe_lt_coe_iff]
  simp [scoreS1, hi, design, neg_mulVec, dotProduct]
  nlinarith [sq_nonneg y]

-- The only weight maximizes the profile, but no length attains it.
example (l : Fin 1 → ℝ) :
    ¬ IsMaxOn (fun x : Unit × (Fin 1 → ℝ) => scoreS1 (-1 : OneEdge) 0 (design x.1 *ᵥ x.2))
      (Set.univ ×ˢ Set.univ) ((), l) := by
  intro h
  have fit := sup_scoreS1_eq_sup_profile (-1 : OneEdge) 0 design
    Set.univ_nonempty Set.univ_nonempty
  have he := (fit.2.2.2.2 () (Set.mem_univ _) l (Set.mem_univ _)).mp h
  exact EReal.coe_ne_top _ (he.2.trans unbounded)

-- For length one, only the second of the two design matrices fits the observation.
example :
    (⨆ x ∈ ({0, 1} : Set OneEdge) ×ˢ ({1} : Set (Fin 1 → ℝ)),
      (scoreS1 1 1 (x.1 *ᵥ x.2) : EReal)) = 0 := by
  have fit := sup_scoreS1_eq_sup_profile (1 : OneEdge) 1 id
    (show ({0, 1} : Set OneEdge).Nonempty from ⟨0, by simp⟩)
    (Set.singleton_nonempty (1 : Fin 1 → ℝ))
  refine fit.2.2.2.1.trans ?_
  rw [iSup_insert, iSup_singleton]
  simp only [profileScore, iSup_singleton, id_eq, zero_mulVec, one_mulVec]
  refine (sup_eq_right.mpr (EReal.coe_le_coe ?_)).trans ?_
  · norm_num [scoreS1, dotProduct]
  · simp [scoreS1]

-- In the nonnegative one-edge fit the profile is attained at the boundary.
example : profileScore (scoreS1 1 (fun _ => -1)) design (Set.Ici 0) () =
    ((-(1 / 2) : ℝ) : EReal) := by
  have h := (isConstrainedMaximizer_iff_eq_profileScore 1 (fun _ => -1) design () 0).mp
    isConstrainedMaximizer_one_neg.1
  rw [← h.2]
  simp [scoreS1, dotProduct]

example : IsMaxOn (fun x : Unit × (Fin 1 → ℝ) => scoreS1 0 0 (design x.1 *ᵥ x.2))
    (Set.univ ×ˢ Set.univ) ((), 1) :=
  (scoreS1_zero_and_isMaxOn_of_det_eq_zero (Q := (0 : OneEdge)) (by simp) 0 design
    Set.univ Set.univ).2 () (Set.mem_univ _) 1 (Set.mem_univ _)

example : scoreS1 (0 : Matrix (Fin 0) (Fin 0) ℝ) 0 0 = 0 := scoreS1_of_isEmpty _ _ _

example : profileScore (scoreS1 1 0) (fun _ : Unit => (0 : Matrix (Fin 1) (Fin 0) ℝ))
    Set.univ () = 0 := by
  rw [(profileScore_of_isEmpty _ _ Set.univ_nonempty).2.2]
  simp [scoreS1]

-- A zero denominator still yields a genuine polynomial for the second score.
example : ∃ p : MvPolynomial (Fin 1) ℝ, p.totalDegree ≤ 2 ∧
    ∀ l, MvPolynomial.eval l p = 0 := by
  obtain ⟨p, hd, he⟩ := (sup_scoreS2_eq_sup_profile 0 0 0 design
    Set.univ_nonempty Set.univ_nonempty).1 () (Set.mem_univ _)
  exact ⟨p, hd, fun l => by rw [he]; simp [scoreS2]⟩

end MathlibExtTest.Biology.PopulationGenetics.Admixture.Profile

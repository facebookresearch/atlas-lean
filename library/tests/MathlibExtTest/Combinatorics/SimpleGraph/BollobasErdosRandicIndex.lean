/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.BigOperators.Fin
import MathlibExt.Combinatorics.SimpleGraph.BollobasErdosRandicIndex

/-!
# Bollobás–Erdős extremal Randić connectivity index theorem tests

Checks `SimpleGraph.randicIndex` and `SimpleGraph.sqrt_sub_one_le_randicIndex` on stars ($K_2$ and
$K_{1,3}$), the complete graph $K_3$, and strict inequality on the $4$-vertex path $P_4$.
-/

@[expose] public section

namespace SimpleGraph.BollobasErdosRandicTest

private def path4 : SimpleGraph (Fin 4) where
  Adj u v := u.1 + 1 = v.1 ∨ v.1 + 1 = u.1
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨fun _ h => by omega⟩

private instance instPath4AdjDecidableRel : DecidableRel path4.Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

/- The $2$-vertex star $K_{1,1}$ attains the $\sqrt{2 - 1} = 1$ minimum. -/
example : randicIndex (starGraph (0 : Fin 2)) = 1 := by
  have hdeg : ∀ v : Fin 2, 1 ≤ (starGraph (0 : Fin 2)).degree v := by decide
  have h := (sqrt_sub_one_le_randicIndex (starGraph (0 : Fin 2)) (by decide) hdeg).2.mpr
    ⟨0, ⟨Iso.refl⟩⟩
  norm_num at h
  exact h

/- The $4$-vertex star $K_{1,3}$ attains the $\sqrt{4 - 1} = \sqrt{3}$ minimum. -/
example : randicIndex (starGraph (0 : Fin 4)) = Real.sqrt 3 := by
  have hdeg : ∀ v : Fin 4, 1 ≤ (starGraph (0 : Fin 4)).degree v := by decide
  have h := (sqrt_sub_one_le_randicIndex (starGraph (0 : Fin 4)) (by decide) hdeg).2.mpr
    ⟨0, ⟨Iso.refl⟩⟩
  norm_num at h
  exact h

/- The triangle $K_3$ has Randić index $3 / 2$, strictly greater than $\sqrt{2}$. -/
example : randicIndex (⊤ : SimpleGraph (Fin 3)) = 3 / 2 ∧
    Real.sqrt 2 < randicIndex (⊤ : SimpleGraph (Fin 3)) := by
  have hd : ∀ v : Fin 3, (⊤ : SimpleGraph (Fin 3)).degree v = 2 := by decide
  have hnbr0 : (⊤ : SimpleGraph (Fin 3)).neighborFinset 0 = {1, 2} := by decide
  have hnbr1 : (⊤ : SimpleGraph (Fin 3)).neighborFinset 1 = {0, 2} := by decide
  have hnbr2 : (⊤ : SimpleGraph (Fin 3)).neighborFinset 2 = {0, 1} := by decide
  have hval : randicIndex (⊤ : SimpleGraph (Fin 3)) = 3 / 2 := by
    simp only [randicIndex, Fin.sum_univ_three, hnbr0, hnbr1, hnbr2, hd]
    norm_num [Finset.sum_pair]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  refine ⟨hval, ?_⟩
  rw [hval, Real.sqrt_lt' (by norm_num)]
  norm_num

/- The $4$-vertex path $P_4$ strictly exceeds $\sqrt{3}$ since it is not isomorphic to a star. -/
example : Real.sqrt 3 < randicIndex path4 := by
  have hdeg : ∀ v : Fin 4, 1 ≤ path4.degree v := by decide
  have h := (sqrt_sub_one_le_randicIndex path4 (by decide) hdeg).1
  norm_num at h
  have hne : randicIndex path4 ≠ Real.sqrt 3 := by
    intro heq
    have hstar := (sqrt_sub_one_le_randicIndex path4 (by decide) hdeg).2.mp (by norm_num [heq])
    rcases hstar with ⟨c, ⟨e⟩⟩
    have hc : (starGraph c).degree c = 3 := by
      rw [degree_starGraph_center, Fintype.card_fin]
    have hp : path4.degree (e.symm c) ≤ 2 := by
      have hall : ∀ v : Fin 4, path4.degree v ≤ 2 := by decide
      exact hall (e.symm c)
    have heq_deg : (starGraph c).degree c = path4.degree (e.symm c) :=
      (e.symm.degree_eq c).symm
    rw [hc] at heq_deg
    omega
  exact lt_of_le_of_ne h hne.symm

end SimpleGraph.BollobasErdosRandicTest

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.RotationMapPower
import MathlibExt.GraphTheory.RotationMapExpansion
import Mathlib.Data.Fin.VecNotation

open MathlibExt.Combinatorics
open scoped BigOperators

namespace MathlibExtTest.RotationMapPower

-- One loop and two crossing edges at each vertex. On crossing, labels 1 and 2 interchange.
private def threeDarts : RotationMap Bool (Fin 3) where
  rot p := if p.2 = 0 then p else (!p.1, Equiv.swap 1 2 p.2)
  rot_rot := by decide

-- The return word is reversed, with the return label of each step (not its outgoing label).
example : (threeDarts.power 3).rot (false, ![1, 0, 0]) = (true, ![0, 0, 2]) := by decide

-- The two-step construction agrees with the existing square, including its reverse dart.
example {V L : Type*} (G : RotationMap V L) (v : V) (i j : L) :
    (G.power 2).rot (v, ![i, j]) =
      let q := G.square.rot (v, (i, j))
      (q.1, ![q.2.1, q.2.2]) := by
  apply Prod.ext
  · rfl
  · funext k
    fin_cases k <;> rfl

private lemma threeDarts_lambda : threeDarts.walkLambda = 1 / 3 := by
  obtain ⟨a, f, hf, hm, he, hmod⟩ := (threeDarts.walkLambda_isGreatest_abs_eigenvalue
    (by decide)).1
  have hs : f false + f true = 0 := by
    rw [Fintype.expect_eq_sum_div_card] at hm
    simpa [Fintype.sum_bool, add_comm] using hm
  have h0 : f false ≠ 0 := by
    intro hz
    apply hf
    funext v
    cases v <;> simp_all
  have ha := congrFun he false
  norm_num [RotationMap.normalizedWalk, threeDarts, Fin.sum_univ_three] at ha
  have hmul : a * f false = -(1 / 3 : ℝ) * f false := by linarith
  rw [mul_right_cancel₀ h0 hmul] at hmod
  norm_num at hmod ⊢
  exact hmod

-- The nonconstant eigenvalue is negative, but the absolute spectral parameter cubes to +1/27.
example : Fintype.card (Fin 3 → Fin 3) = 27 ∧ (threeDarts.power 3).walkLambda = 1 / 27 := by
  obtain ⟨-, -, hp⟩ := threeDarts.spectral_expansion_power 3 (by decide)
  rw [threeDarts_lambda] at hp
  exact ⟨by decide, by norm_num at hp ⊢; exact hp⟩

-- No positive-degree hypothesis is required: a positive-length power has no labels in degree zero.
example {V : Type*} [Fintype V] (G : RotationMap V Empty) :
    (G.power 3).walkLambda = G.walkLambda ^ 3 ∧ Fintype.card (Fin 3 → Empty) = 0 :=
  ⟨(G.spectral_expansion_power 3 (by decide)).2.2, by simp⟩

end MathlibExtTest.RotationMapPower

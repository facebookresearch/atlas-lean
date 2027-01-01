/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.AllelopathicPhytoplanktonFear.BoundaryEquilibria
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Tests for the boundary equilibria of the allelopathic phytoplankton model with fear, at
`a = 4/5`, `b = 1/2`, `m = 1/2`, so `k* = 1/4`: weak fear `k = 1/5`, strong fear `k = 2/5` and fear
at the threshold `k = k*` with weak competition `c = 1/2`; and strong competition `c = 11/10`. The
origin repels for all positive parameters. -/

open Domains.Biology.Dynamics.AllelopathicPhytoplanktonFear
open Domains.Biology.Ecology.ConsumerResourceInvasion (IsHyperbolic)
open MathlibExt.Biology.Dynamics.PlanarStability

namespace DomainsTest.Biology.Dynamics.AllelopathicPhytoplanktonFear.BoundaryEquilibria

-- `(1/2, 0)` is not an equilibrium: alone, the toxic species grows from half its capacity.
example : field (4 / 5) (1 / 2) (1 / 2) (1 / 5) (1 / 2) ![1 / 2, 0] ≠ 0 := by
  rw [Ne, (boundary_equilibria (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).1 _ _ (Or.inr rfl)]
  norm_num

-- Weak fear `k = 1/5 < k*`: the non-toxic species can invade `(1, 0)`, a hyperbolic saddle.
example : 0 < jacobian (4 / 5) (1 / 2) (1 / 2) (1 / 5) (1 / 2) 1 0 1 1 ∧
    IsHyperbolic (field (4 / 5) (1 / 2) (1 / 2) (1 / 5) (1 / 2)) ![1, 0] ∧
    linearType (jacobian (4 / 5) (1 / 2) (1 / 2) (1 / 5) (1 / 2) 1 0).trace
      (jacobian (4 / 5) (1 / 2) (1 / 2) (1 / 5) (1 / 2) 1 0).det = .saddle := by
  obtain ⟨-, -, hinv, -, -, -, hsaddle, -⟩ := boundary_equilibria (a := 4 / 5) (b := 1 / 2)
    (c := 1 / 2) (k := 1 / 5) (m := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  exact ⟨hinv.2 (by norm_num), hsaddle (by norm_num)⟩

-- Strong fear `k = 2/5 > k*`: the non-toxic species cannot invade `(1, 0)`, where every
-- eigenvalue of the linearization has negative real part.
example : jacobian (4 / 5) (1 / 2) (1 / 2) (2 / 5) (1 / 2) 1 0 1 1 ≤ 0 ∧
    (jacobian (4 / 5) (1 / 2) (1 / 2) (2 / 5) (1 / 2) 1 0).IsHurwitz := by
  obtain ⟨-, -, hinv, -, -, hnode, -⟩ := boundary_equilibria (a := 4 / 5) (b := 1 / 2)
    (c := 1 / 2) (k := 2 / 5) (m := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  refine ⟨not_lt.1 fun h => absurd (hinv.1 h) (by norm_num), ?_⟩
  rw [isHurwitz_iff_isLinearlyStable, isLinearlyStable_iff_linearType]
  exact Or.inl (hnode (by norm_num)).2

-- Fear at the threshold `k = 1/4 = k*`: `(1, 0)` is not hyperbolic, as `(1, -2)` is an eigenvector
-- of its linearization for the eigenvalue `0`. So neither case for `(1, 0)` extends to `k = k*`.
example : ¬ IsHyperbolic (field (4 / 5) (1 / 2) (1 / 2) (1 / 4) (1 / 2)) ![1, 0] := by
  intro h
  have hder := ((boundary_equilibria (a := 4 / 5) (b := 1 / 2) (c := 1 / 2) (k := 1 / 4)
    (m := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.1 1 0
    (by norm_num)).fderiv
  refine h 0 (Module.End.hasEigenvalue_of_hasEigenvector (x := ![1, -2])
    ⟨Module.End.mem_eigenspace_iff.2 ?_, fun h0 => ?_⟩) Complex.zero_re
  · ext i
    fin_cases i <;>
      norm_num [hder, jacobian, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simpa using congrFun h0 0

-- Strong competition `c = 11/10 > 1`: the toxic species cannot invade `(0, 1)`, a hyperbolic
-- stable node.
example : jacobian (4 / 5) (1 / 2) (11 / 10) (1 / 5) (1 / 2) 0 1 0 0 ≤ 0 ∧
    IsHyperbolic (field (4 / 5) (1 / 2) (11 / 10) (1 / 5) (1 / 2)) ![0, 1] ∧
    linearType (jacobian (4 / 5) (1 / 2) (11 / 10) (1 / 5) (1 / 2) 0 1).trace
      (jacobian (4 / 5) (1 / 2) (11 / 10) (1 / 5) (1 / 2) 0 1).det = .stableNode := by
  obtain ⟨-, -, -, hinv, -, -, -, hnode, -⟩ := boundary_equilibria (a := 4 / 5) (b := 1 / 2)
    (c := 11 / 10) (k := 1 / 5) (m := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  exact ⟨not_lt.1 fun h => absurd (hinv.1 h) (by norm_num), hnode (by norm_num)⟩

-- The origin is a source, so its linearization is never stable.
example {a b c k m : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hk : 0 < k) (hm : 0 < m) :
    ¬ (jacobian a b c k m 0 0).IsHurwitz := by
  intro h
  obtain ⟨z, hz⟩ := spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ
    ((jacobian a b c k m 0 0).map (algebraMap ℝ ℂ))
  exact (h z hz).not_gt ((boundary_equilibria ha hb hc hk hm).2.2.2.2.1 z hz)

end DomainsTest.Biology.Dynamics.AllelopathicPhytoplanktonFear.BoundaryEquilibria

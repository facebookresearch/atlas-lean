/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.RatioDependentPredatorPrey
import Mathlib.Tactic.NormNum

/-!
# Tests for the ratio-dependent predator-prey equilibrium

Concrete positive parameters exercise the predator-free equilibrium, coexistence and unique
coordinates, and the independent failure of each strict existence condition.

Sources: S.-B. Hsu, T.-W. Hwang and Y. Kuang, "Global analysis of the Michaelis-Menten-type
ratio-dependent predator-prey system", J. Math. Biol. 42 (2001), 489-506,
doi:10.1007/s002850100079, §2.1, p. 493, and p. 503 (the existence condition, with carrying
capacity `K = a / b`); M. W. Yasin, N. Ahmed, M. S. Iqbal, A. Raza, M. Rafiq, E. M. T. Eldin and
I. Khan, "Spatio-temporal numerical modeling of stochastic predator-prey model",
Sci. Rep. 13 (2023), doi:10.1038/s41598-023-28324-6, Results and discussion section,
equilibria of Eqs. (2)-(3) (the explicit interior point).
-/

namespace DomainsTest.Biology.RatioDependentPredatorPrey

open WantedExt.Biology.RatioDependentPredatorPreyWanted

example : IsEquilibrium 3 2 1 1 2 1 (3 / 2) 0 := by
  exact (coexistence_iff 3 2 1 1 2 1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)).1

example : IsInteriorEquilibrium 3 2 1 1 2 1 (5 / 4) (5 / 4) := by
  have h := coexistence_iff 3 2 1 1 2 1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨P, Q, hPQ⟩ := h.2.1.mpr (by norm_num)
  obtain ⟨hP, hQ⟩ := h.2.2 P Q hPQ
  norm_num at hP hQ
  simpa only [hP, hQ] using hPQ

example (P Q : ℝ) (h : IsInteriorEquilibrium 3 2 1 1 2 1 P Q) :
    P = 5 / 4 ∧ Q = 5 / 4 := by
  have hpoint := (coexistence_iff 3 2 1 1 2 1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2 P Q h
  convert hpoint using 1 <;> norm_num

example : ¬ ∃ P Q, IsInteriorEquilibrium 3 2 1 1 1 2 P Q := by
  have h := (coexistence_iff 3 2 1 1 1 2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)).2.1
  simpa using h

example : ¬ ∃ P Q, IsInteriorEquilibrium 1 2 5 1 2 1 P Q := by
  have h := (coexistence_iff 1 2 5 1 2 1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)).2.1
  norm_num at h
  simpa only [not_exists] using h

end DomainsTest.Biology.RatioDependentPredatorPrey

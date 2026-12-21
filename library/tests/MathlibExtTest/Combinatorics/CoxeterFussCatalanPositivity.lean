/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.CoxeterFussCatalanPositivity

/-! # Concrete instances of positivity for Coxeter q-Fuss–Catalan polynomials -/

open Polynomial
open MathlibExt.Combinatorics.CoxeterFussCatalanPositivityAIMProbabilityProblem148Wanted

example : ∃ P : ℕ[X], P.map (Nat.castRingHom ℤ) * ([2, 3].map qInt).prod =
    ([8, 9].map qInt).prod :=
  coxeterFussCatalanPositive_holds (.A 2) (show 1 ≤ 2 from by decide) 2 (by decide)

example : ∃ P : ℕ[X], P.map (Nat.castRingHom ℤ) * ([2, 4].map qInt).prod =
    ([6, 8].map qInt).prod :=
  coxeterFussCatalanPositive_holds (.B 2) (Nat.le_refl 2) 1 (by decide)

example : ∃ P : ℕ[X], P.map (Nat.castRingHom ℤ) * ([4, 2, 4, 6].map qInt).prod =
    ([16, 14, 16, 18].map qInt).prod :=
  coxeterFussCatalanPositive_holds (.D 4) (Nat.le_refl 4) 2 (by decide)

example : ∃ P : ℕ[X], P.map (Nat.castRingHom ℤ) * ([2, 6, 10].map qInt).prod =
    ([32, 36, 40].map qInt).prod :=
  coxeterFussCatalanPositive_holds .H3 True.intro 3 (by decide)

example : ∃ P : ℕ[X], P.map (Nat.castRingHom ℤ) * ([2, 5, 6, 8, 9, 12].map qInt).prod =
    ([14, 17, 18, 20, 21, 24].map qInt).prod :=
  coxeterFussCatalanPositive_holds .E6 True.intro 1 (by decide)

example : ∃ P : ℕ[X], P.map (Nat.castRingHom ℤ) * ([2, 8, 12, 14, 18, 20, 24, 30].map qInt).prod =
    ([32, 38, 42, 44, 48, 50, 54, 60].map qInt).prod :=
  coxeterFussCatalanPositive_holds .E8 True.intro 1 (by decide)

example : ∃ P : ℕ[X], P.map (Nat.castRingHom ℤ) * ([2, 5].map qInt).prod =
    ([17, 20].map qInt).prod :=
  coxeterFussCatalanPositive_holds (.I2 5) (show 3 ≤ 5 from by decide) 3 (by decide)

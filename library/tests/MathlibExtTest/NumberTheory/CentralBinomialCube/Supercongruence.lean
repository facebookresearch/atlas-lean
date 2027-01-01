/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CentralBinomialCube.Supercongruence

open MathlibExt.NumberTheory.OeisA79727Wanted

-- The sum at the smallest admissible prime, `p = 3`.
example : centralBinomialCubeSum 6 = 805243257 := by decide

-- The theorem at `p = 3`: the modulus is `27` and the residue `9`, so `p ∣ a(6)` but `p³ ∤ a(6)`.
example : Nat.ModEq 27 (centralBinomialCubeSum 6) 9 :=
  central_binomial_cube_prime_predecessor_congruence_holds 3 ⟨by decide, by decide⟩

-- The next admissible prime, `p = 5`, where `p - 1` is divisible by `4`.
example : Nat.ModEq 125 (centralBinomialCubeSum 20) 25 :=
  central_binomial_cube_prime_predecessor_congruence_holds 5 ⟨by decide, by decide⟩

-- The prime `7` is not in the residue classes: the hypothesis fails.
example : ¬ MathlibExt.NumberTheory.OeisA3625Wanted.IsPrimeThreeFiveSixModSeven 7 := by
  rintro ⟨-, h⟩
  omega

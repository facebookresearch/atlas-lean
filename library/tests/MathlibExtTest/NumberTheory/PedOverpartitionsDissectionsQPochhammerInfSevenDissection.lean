/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PedOverpartitionsDissectionsQPochhammerInfSevenDissection

/-!
# Tests for Ramanujan's 7-dissection of Euler's product

The 7-dissection `MetaMathlibExt.qPochhammerInf_seven_dissection` at the real point `q = 1/2`, at
the non-real point `q = i/2`, and a rearranged corollary in which the term `-q^2 f_49` is moved
to the left-hand side.
-/

namespace MathlibExtTest.NumberTheory.PedOverpartitionsDissectionsQPochhammerInfSevenDissection

open MetaMathlibExt MetaMathlibExt.QPochhammer

/-- The 7-dissection at the real point `q = 1/2`, with `A`, `B`, `C` written out. -/
example :
    qPochhammerInfRaw (1 / 2) (1 / 2) =
      qPochhammerInfRaw ((1 / 2) ^ 49) ((1 / 2) ^ 49) *
        (ramanujanThetaRaw (-((1 / 2) ^ 7) ^ 2) (-((1 / 2) ^ 7) ^ 5) /
            ramanujanThetaRaw (-(1 / 2) ^ 7) (-((1 / 2) ^ 7) ^ 6) -
          1 / 2 * ramanujanThetaRaw (-((1 / 2) ^ 7) ^ 3) (-((1 / 2) ^ 7) ^ 4) /
            ramanujanThetaRaw (-((1 / 2) ^ 7) ^ 2) (-((1 / 2) ^ 7) ^ 5) -
          (1 / 2) ^ 2 +
          (1 / 2) ^ 5 * ramanujanThetaRaw (-(1 / 2) ^ 7) (-((1 / 2) ^ 7) ^ 6) /
            ramanujanThetaRaw (-((1 / 2) ^ 7) ^ 3) (-((1 / 2) ^ 7) ^ 4)) :=
  qPochhammerInf_seven_dissection (1 / 2) (by norm_num)

/-- The 7-dissection at the non-real point `q = i/2`. -/
example :
    qPochhammerInfRaw (Complex.I / 2) (Complex.I / 2) =
      qPochhammerInfRaw ((Complex.I / 2) ^ 49) ((Complex.I / 2) ^ 49) *
        (ramanujanThetaRaw (-((Complex.I / 2) ^ 7) ^ 2) (-((Complex.I / 2) ^ 7) ^ 5) /
            ramanujanThetaRaw (-(Complex.I / 2) ^ 7) (-((Complex.I / 2) ^ 7) ^ 6) -
          Complex.I / 2 * ramanujanThetaRaw (-((Complex.I / 2) ^ 7) ^ 3)
              (-((Complex.I / 2) ^ 7) ^ 4) /
            ramanujanThetaRaw (-((Complex.I / 2) ^ 7) ^ 2) (-((Complex.I / 2) ^ 7) ^ 5) -
          (Complex.I / 2) ^ 2 +
          (Complex.I / 2) ^ 5 * ramanujanThetaRaw (-(Complex.I / 2) ^ 7)
              (-((Complex.I / 2) ^ 7) ^ 6) /
            ramanujanThetaRaw (-((Complex.I / 2) ^ 7) ^ 3) (-((Complex.I / 2) ^ 7) ^ 4)) :=
  qPochhammerInf_seven_dissection (Complex.I / 2) (by norm_num)

/-- Corollary: `f_1 + q^2 f_49 = f_49 (B(q^7)/C(q^7) - q A(q^7)/B(q^7) + q^5 C(q^7)/A(q^7))`. -/
example (q : ℂ) (hq : ‖q‖ < 1) :
    qPochhammerInfRaw q q + q ^ 2 * qPochhammerInfRaw (q ^ 49) (q ^ 49) =
      qPochhammerInfRaw (q ^ 49) (q ^ 49) *
        (ramanujanThetaRaw (-(q ^ 7) ^ 2) (-(q ^ 7) ^ 5) /
            ramanujanThetaRaw (-q ^ 7) (-(q ^ 7) ^ 6) -
          q * ramanujanThetaRaw (-(q ^ 7) ^ 3) (-(q ^ 7) ^ 4) /
            ramanujanThetaRaw (-(q ^ 7) ^ 2) (-(q ^ 7) ^ 5) +
          q ^ 5 * ramanujanThetaRaw (-q ^ 7) (-(q ^ 7) ^ 6) /
            ramanujanThetaRaw (-(q ^ 7) ^ 3) (-(q ^ 7) ^ 4)) := by
  have h := qPochhammerInf_seven_dissection q hq
  simp only at h
  linear_combination h

end MathlibExtTest.NumberTheory.PedOverpartitionsDissectionsQPochhammerInfSevenDissection

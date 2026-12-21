/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.NumberTheory.Height.AsymptoticDobrowolski
public import MathlibExt.NumberTheory.Height.StewartDegreeBound

/-!
# Known Dobrowolski and earlier Mahler-measure bounds

These four literature results are private requests, not completed proofs. The actual polynomial,
height and optimization model, including the strict/non-strict equivalence, are implemented
upstream. Stewart's degree bound `stewart_degreeBound`, formerly the fifth request here, is proved
in `MathlibExt/NumberTheory/Height/StewartDegreeBound.lean`, which this module imports.
Sources: catalogue C40b and Voutier, arXiv:1211.3110v1, Introduction, lines 68–87 and 104–117.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.AsymptoticDobrowolski

open NumberField

/-- **Dobrowolski's lower bound for the asymptotic Dobrowolski constant.** The asymptotic
Dobrowolski constant is at least $1$, as an extended real number.

Source: Dobrowolski (1979), as reported by Voutier, coefficient `1`. -/
theorem_wanted dobrowolski_one_le_asymptoticConstant :
    (1 : EReal) ≤ asymptoticDobrowolskiConstant

/-- **Cantor–Straus lower bound for the asymptotic Dobrowolski constant.** The asymptotic
Dobrowolski constant is at least $2$, as an extended real number.

Source: Cantor--Straus (1982), as reported by Voutier, coefficient `2`. -/
theorem_wanted cantorStraus_two_le_asymptoticConstant :
    (2 : EReal) ≤ asymptoticDobrowolskiConstant

/-- **Louboutin's lower bound for the asymptotic Dobrowolski constant.** The asymptotic
Dobrowolski constant is at least $9/4$, as an extended real number.

Source: Louboutin (1983), as reported by Voutier, coefficient `9/4`. -/
theorem_wanted louboutin_nine_fourths_le_asymptoticConstant :
    ((9 : ℝ) / 4 : EReal) ≤ asymptoticDobrowolskiConstant

end MathlibExt.NumberTheory.AsymptoticDobrowolski

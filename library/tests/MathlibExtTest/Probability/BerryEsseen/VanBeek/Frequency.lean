/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BerryEsseen.VanBeek.Frequency

/-!
At zero frequency the Taylor bound vanishes and the modulus
estimate gives one. The normalized power bound at sample size
one has no damping factor.
-/

namespace BerryEsseen.VanBeek

open MeasureTheory BerryEsseenModel ProbabilityTheory

example {μ : Measure ℝ} (h : IsStandardizedLaw μ) : charError μ 0 ≤ 0 := by
  simpa using char_error_le h 0

example {μ : Measure ℝ} (h : IsStandardizedLaw μ) : ‖charFun μ 0‖ ≤ 1 := by
  simpa using char_decay (s := 0) h le_rfl (by simp)

example {μ : Measure ℝ} (h : IsStandardizedLaw μ) (t : ℝ) :
    charError (normalizedLaw μ 1) t ≤ charError μ t := by
  let := h.probability
  simpa using char_error_pow (n := 1) (t := t) (u := t) h (by simp)
    (norm_charFun_le_one t) (norm_charFun_le_one t)

end BerryEsseen.VanBeek

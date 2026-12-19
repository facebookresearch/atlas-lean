/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NumberField.QuadraticDedekindZeta
import Mathlib.NumberTheory.DirichletCharacter.Basic

open NumberField MetaMathlibExt

-- The factorization also accepts the Dirichlet character defined by its values modulo |D|.
example {K : Type*} [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    (χ : DirichletCharacter ℂ (discr K).natAbs)
    (hχ : ∀ n : ℕ, χ n = (kroneckerSym (discr K) n : ℂ)) {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s = riemannZeta s * LSeries (fun n : ℕ => χ n) s := by
  simpa only [hχ] using dedekindZeta_eq_riemannZeta_mul_quadraticLSeries hK hs

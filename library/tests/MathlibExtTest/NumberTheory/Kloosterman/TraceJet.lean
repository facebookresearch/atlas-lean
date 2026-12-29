/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Kloosterman.TraceJet
import Mathlib.FieldTheory.Finite.Basic

/-! # Tests of the cleared trace and its jet -/

open MetaMathlibExt.Kloosterman Polynomial Finset

-- The initial exponent is 1, even in characteristic two.
example (b : ZMod 2) : (tracePoly 2 0 1 b).natDegree = 2 :=
  natDegree_tracePoly one_ne_zero

-- The order bound does not require that the coefficient index be below M.
example (a b t : ZMod 3) :
    ((C (X ^ 5) * (1 + C X * X) ^ 2 * traceJet 3 1 4 a b t ^ 2).coeff 5).natDegree ≤ 15 :=
  natDegree_traceJet_term 3 1 4 a b t 2 3 2 5

-- In a field the nilpotent parameter is zero.
example (a b : ZMod 3) :
    eval₂ (RingHom.id _) 1 (tracePoly 3 0 a b) =
      eval₂ (eval₂RingHom (RingHom.id _) 1) 0 (traceJet 3 0 1 a b (a + b)) := by
  simpa using eval_traceJet (p := 3) (m := 0) (RingHom.id _) a b (a + b) 1 1 0
    (by simp) one_ne_zero (by simp)

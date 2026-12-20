/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.SystemsBiology.DifferentialInvariantModelRejection
import Mathlib.Analysis.Calculus.Deriv.Basic

@[expose] public section

open DifferentialInvariant MvPolynomial

-- The polynomial coordinates distinguish a signal from its time derivative.
example (t : ℝ) : signalJet (fun _ : Unit => id) t ((), 1) = 1 := by
  simp [signalJet]

-- A one-parameter invariant y' = p y uses the same p for both sampled rows.
example (y : ℝ → ℝ) (t : Fin 2 → ℝ) (p : ℝ) (h : ∀ s, deriv y s = p * y s) :
    let jets := fun j => signalJet (fun _ : Unit => y) (t j)
    let A := design (fun _ : Fin 1 => X ((), 0)) jets
    let b := response (X ((), 1)) jets
    A.toEuclideanLin (WithLp.toLp 2 (fun _ => p)) = b := by
  intro jets A b
  ext j
  change (∑ i : Fin 1, MvPolynomial.eval (jets j) (X ((), 0)) * p) =
    MvPolynomial.eval (jets j) (X ((), 1))
  simp [jets, signalJet, h, mul_comm]

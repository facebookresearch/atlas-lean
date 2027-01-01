/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.GaussianWindowPairFibers
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- An independent check from the densities rather than their quadratic log ratio.
open Real in
example (t T m n x : ℝ) (pt : 0<t) (pT : 0<T) :
    let k := fun a u => sqrt a*exp (-a*(x-u)^2/2)
    log (k T n/k t m)=log (T/t)/2+(t*(x-m)^2-T*(x-n)^2)/2 := by
  intro k; dsimp only [k]; rw [log_div (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_exp,log_exp,log_sqrt pT.le,log_sqrt pt.le,log_div pT.ne' pt.ne']; ring

-- Opposite mean pairs give identical likelihoods relative to their own denominators,
-- not identical densities. The same two windows are obtained at two log levels.
open Real in
example (x : ℝ) :
    let L := fun m n t : ℝ => log 2/2+((t-m)^2-2*(t-n)^2)/2
    L 2 1 x=L (-2) (-1) x ∧ L 2 1 (-2)=log 2/2-1 ∧ L 2 1 1=log 2/2+1/2 := by
  intro L; dsimp only [L]; exact ⟨by ring,by ring,by ring⟩

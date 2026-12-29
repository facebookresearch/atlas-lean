/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Labor.UrnBallHiringEmployment
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Properties of the urn-ball hiring probabilities

In a large directed-search market, a longer queue raises the probability that a firm hires
and lowers the probability that a given applicant gets the job. For a positive queue length
$a$, the two probabilities satisfy $h(a) = a q(a)$. With positive vacancy and application
costs $C$ and $S$, the comparison $C q(a) / f(a) ≥ S$ determines the maximal queue length.

The functions and cutoff come from `urnBallHiringEmployment`. The convention $q(0) = 1$
belongs to that specification. The logarithmic identity and the cost comparison concern
positive queues.

## References

* [A. Delacroix and S. Shi, *Directed Search On the Job and the Wage Ladder* (2003 working
  paper, p. 8, (2.3)–(2.5), p. 15, (3.3) and the following sentence, and p. 17,
  (4.5)–(4.7))][delacroix2003directed].
-/

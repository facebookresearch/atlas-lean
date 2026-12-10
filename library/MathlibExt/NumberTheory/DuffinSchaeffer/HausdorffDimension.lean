/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`LeanEval/NumberTheory/DuffinSchaefferConjecture.lean` (leanprover/lean-eval),
problem `annals_duffin_schaeffer_conjecture` at commit 38361be884302c7edce1908c4aef8296eb2cb27e.
Copyright 2026 Lean FRO, LLC.
Authors: Katerina Hristova, Kevin Buzzard
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).

The statement of Corollary 3 in `corollary_3_of_theorem1` is adapted from this source.
The proof is new.
-/

module

public import MathlibExt.NumberTheory.DuffinSchaeffer.HausdorffDimension.LowerBound
public import MathlibExt.NumberTheory.DuffinSchaeffer.MassTransference

/-!
# The Duffin–Schaeffer set: Hausdorff dimension from Theorem 1

Corollary 3 of D. Koukoulopoulos and J. Maynard (*On the Duffin–Schaeffer conjecture*, Ann. of
Math. 192 (2020), 251–307) computes the Hausdorff dimension of $\mathcal{A}(\psi)$ for
$\psi$ with values in $[0, 1/2]$: $\dim_{\mathcal{H}} \mathcal{A}(\psi) = \min(s(\psi), 1)$.
They derive it from their Theorem 1 and the mass transference principle of V. Beresnevich and
S. Velani (*A mass transference principle and the Duffin–Schaeffer conjecture for Hausdorff
measures*, Ann. of Math. 164 (2006), 971–992).

## Main statements

* `corollary_3_of_theorem1`: Theorem 1 implies Corollary 3.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.DuffinSchaefferConjectureWanted.DuffinSchaefferConjecture

open NNReal ENNReal

/-- **Koukoulopoulos–Maynard Corollary 3 from Theorem 1.** Assume Koukoulopoulos–Maynard
Theorem 1 (`Theorem1Statement`). Let $\psi$ be a function from the positive integers to
$[0, 1/2]$. Then the Hausdorff dimension of $\mathcal{A}(\psi)$, the set of
$\alpha \in [0, 1]$ with infinitely many coprime solutions of $|\alpha - a/q| \le \psi(q)/q$,
equals $\min(s(\psi), 1)$, where $s(\psi)$ is the infimum of the exponents $\beta \ge 0$ for which
$\sum_{q \ge 1} \varphi(q) (\psi(q)/q)^{\beta}$ converges. The lower bound uses the mass
transference principle of Beresnevich and Velani (`massTransferenceDimStatement`). -/
theorem corollary_3_of_theorem1 (h : Theorem1Statement) (ψ : ℕ+ → ℝ≥0)
    (hψ : ∀ n, ψ n ∈ Set.Icc 0 (1 / 2)) : dimH (𝒜 ψ) = min (s_inf ψ) 1 :=
  le_antisymm (dimH_𝒜_le ψ hψ) (le_dimH_𝒜_of_massTransference
    MathlibExt.NumberTheory.DuffinSchaeffer.massTransferenceDimStatement h ψ hψ)

end MathlibExt.NumberTheory.DuffinSchaefferConjectureWanted.DuffinSchaefferConjecture

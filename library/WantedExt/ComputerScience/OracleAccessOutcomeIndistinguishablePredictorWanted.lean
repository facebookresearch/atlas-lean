/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.ComputerScience.OutcomeIndistinguishability
public import CSLibExt.ComputerScience.OutcomeIndistinguishabilityCircuits
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section

namespace WantedExt.ComputerScience.OracleAccessOutcomeIndistinguishablePredictorWanted

open Cslib.Crypto.OutcomeIndistinguishability

open Classical in
/-- **Existence of oracle-access outcome-indistinguishable predictors.** There is a
universal positive integer $C$ with the following property. Let $X\subseteq\{0,1\}^d$.
Assume $d\le s$ and $d\le q$, so both the size and query budgets are at least the input
length, and assume every test in $\mathcal A$ is implemented by an oracle circuit of
size at most $s$ making at most $q$ calls. Circuits use the fan-in-two specialization
of the complete Boolean basis with free constants. For every law $D$ on $X\times\{0,1\}$
and every $\varepsilon>0$, there is a predictor $p:X\to[0,1]$ computed by an ordinary
circuit of size at most $s\cdot q^t$ for some natural number $t$ with
$t\varepsilon^2\le C$. This is how the bound $s\cdot q^{O(1/\varepsilon^2)}$ is read.
With oracle access to this same $p$, each test has acceptance probabilities differing
by at most $\varepsilon$ between one draw from $D$ and one draw with the same
individual marginal and a fresh Bernoulli outcome of parameter $p(x)$.

Source: C. Dwork, M. P. Kim, O. Reingold, G. N. Rothblum and G. Yona,
*Outcome Indistinguishability*, STOC 2021; locations in arXiv:2011.13426v1, Theorem 3 (§1.2)
and Theorem 5.4 (§5.2). -/
theorem_wanted exists_oracleAccess_outcomeIndistinguishable_predictor :
    ∃ C : ℕ, 0 < C ∧
      ∀ (d s q : ℕ) (_hd : d ≤ s) (_hdq : d ≤ q) (X : Set (Fin d → Bool))
        (𝒜 : Set (Distinguisher X 0 1 .oracleAccess))
        (_h𝒜 : ∀ A ∈ 𝒜, hasOracleCircuit (X := X) s q A)
        (D : PMF (X × Bool)) (ε : {e : ℝ // 0 < e}),
        ∃ (p : X → unitInterval) (t : ℕ),
          (t : ℝ) * (ε : ℝ) ^ 2 ≤ (C : ℝ) ∧
          hasPredictorCircuit (X := X) (s * q ^ t) p ∧
          (outcomeIndistinguishability D p 0 1 (fun _ => p) (fun _ => false)
            (Eq.refl p) .oracleAccess).1 𝒜 ε

end WantedExt.ComputerScience.OracleAccessOutcomeIndistinguishablePredictorWanted

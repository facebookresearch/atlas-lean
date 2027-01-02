/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Classes
public import CSLibExt.ComputerScience.OutcomeIndistinguishability
public import CSLibExt.ComputerScience.OutcomeIndistinguishabilityRunningTime

/-!
# Hardness of oracle-access outcome indistinguishability from `BPP ≠ PSPACE`

Assume `BPP ≠ PSPACE`. Then there are individuals `X d ⊆ {0, 1}ᵈ`, distributions on
individual–outcome pairs that can be sampled in time `exp(poly(d))`, and classes of `poly(d)`
oracle-access distinguishers running in time `poly(d)` such that, for some `ε = 1 / poly(d)`, no
predictor running in time `poly(d)` is `ε`-outcome indistinguishable for them.

The statement is asymptotic in `d`: the instance and the predictor are families indexed by `d`, and
running times are those of single algorithms that work for every `d`. Three predicates of
`CSLibExt.ComputerScience.OutcomeIndistinguishabilityRunningTime` make them precise.

* `IsExpTimeSampleable`: a family of distributions is sampled in time `exp(poly(d))`.
* `IsPolyTimeDistinguisherFamily`: one randomized oracle algorithm, given the index of the
  distinguisher, runs all the distinguishers in time `poly(d)`.
* `IsPolyTimePredictor`: a randomized algorithm computes the predictions in time `poly(d)`.

Polynomial time is `MetaMathlibExt.ComplexityTheory.IsPolyTime`, oracle algorithms are run by
`Cslib.Complexity.Classes.evalOracle`, and outcome indistinguishability is
`Cslib.Crypto.OutcomeIndistinguishability.outcomeIndistinguishability`.

Source: C. Dwork, M. P. Kim, O. Reingold, G. N. Rothblum and G. Yona, *Outcome
Indistinguishability*, STOC 2021, arXiv:2011.13426, Theorem 6 (Section 1.2) and Corollary 6.11
(Section 6.3) (not read; unverified).
-/

@[expose] public section

namespace Cslib.Crypto.OutcomeIndistinguishability

open Cslib.Complexity.Classes
open Filter

/-- **Oracle-access outcome indistinguishability is hard if $\mathrm{BPP} \ne \mathrm{PSPACE}$.**
Assume $\mathrm{BPP} \ne \mathrm{PSPACE}$. Then there are, for each $d \in \mathbb{N}$, a set
$X_d \subseteq \{0,1\}^d$, a distribution $D_d$ on $X_d \times \{0,1\}$ and a class $\mathcal{A}_d$
of oracle-access distinguishers for one individual–outcome pair, and there are polynomials $m$ and
$e$ with natural-number coefficients, such that the following hold.

* The family $(D_d)$ can be sampled in time $\exp(\mathrm{poly}(d))$.
* The class $\mathcal{A}_d$ consists of $m(d)$ distinguishers, listed with possible repetitions,
  which run in time $\mathrm{poly}(d)$: one randomized oracle algorithm, given the index of the
  distinguisher, runs all of them.
* For $\varepsilon_d = 1 / (e(d) + 1)$, no family of predictors $p_d : X_d \to [0,1]$ running in
  time $\mathrm{poly}(d)$ is $\varepsilon_d$-outcome indistinguishable for $\mathcal{A}_d$ at all
  sufficiently large $d$. That is, for every such family there are infinitely many $d$ for which
  some $A \in \mathcal{A}_d$ with oracle $p_d$ outputs $1$ on $(x, y)$ and on $(x, \tilde y)$ with
  probabilities that differ by more than $\varepsilon_d$, where $(x, y)$ is drawn from $D_d$ and,
  given $x$, $\tilde y$ is $1$ with probability $p_d(x)$.

The predictors may be computed by randomized algorithms with error probability at most $1/3$, as in
the definition of $\mathrm{BPP}$; deterministic algorithms are a special case. The sets, the
distributions, the classes and the polynomials do not depend on the predictors. The summand $1$ in
$\varepsilon_d$ only makes it positive. An oracle-access distinguisher gets no description of the
predictor, so the description length in the definition of outcome indistinguishability is $0$.

Source: C. Dwork, M. P. Kim, O. Reingold, G. N. Rothblum and G. Yona, *Outcome
Indistinguishability*, STOC 2021, arXiv:2011.13426, Theorem 6 (Section 1.2) and Corollary 6.11
(Section 6.3) (not read; unverified). -/
theorem_wanted exists_oracleAccess_hard_of_bpp_ne_pspace (h : BPP ≠ PSPACE) :
    ∃ X : ℕ → Finset (List Bool), (∀ d, ∀ x ∈ X d, x.length = d) ∧
      ∃ D : (d : ℕ) → PMF (X d × Bool), IsExpTimeSampleable D ∧
        ∃ (m : Polynomial ℕ) (A : (d : ℕ) → Fin (m.eval d) → Distinguisher (X d) 0 1 .oracleAccess),
          IsPolyTimeDistinguisherFamily A ∧
            ∃ e : Polynomial ℕ, ∀ p : (d : ℕ) → X d → unitInterval, IsPolyTimePredictor p →
              ¬ ∀ᶠ d in atTop,
                (outcomeIndistinguishability (D d) (p d) 0 1 (fun _ => p d) Fin.elim0 rfl
                  .oracleAccess).1 (Set.range (A d))
                    ⟨1 / (((e.eval d : ℕ) : ℝ) + 1), by positivity⟩

end Cslib.Crypto.OutcomeIndistinguishability

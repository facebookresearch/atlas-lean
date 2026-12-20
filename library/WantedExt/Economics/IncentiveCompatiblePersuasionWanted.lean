/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import WantedExt.Economics.PersuasionMechanismsWanted
import all WantedExt.Economics.PersuasionMechanismsWanted

/-!
# Incentive-compatible persuasion mechanisms

In persuasion of a privately informed receiver, as modelled by
`WantedExt.Economics.PersuasionMechanismsWanted.persuasionMechanism`, a persuasion mechanism is
incentive compatible if and only if its interim action is nonincreasing, its interim utility at
each type `r` is the integral of the interim action over `[r, 1]`, and the interim utility of
type `0` is the expected state (`incentiveCompatible_iff`).

## References

* [A. Kolotilin, T. Mylovanov, A. Zapechelnyuk and M. Li, *Persuasion of a privately informed
  receiver* (Section 2.2, Lemma 1)][kolotilin2017persuasion].
-/

@[expose] public section

namespace WantedExt.Economics.IncentiveCompatiblePersuasionWanted

open Set unitInterval
open WantedExt.Economics.PersuasionMechanismsWanted

/-- **Incentive-compatible persuasion mechanisms.** In persuasion of a privately informed
receiver, let the state $\omega \in [0, 1]$ have law $F$, a probability measure on $[0, 1]$ with
$0 < \mathbb{E}[\omega] < 1$, where $\mathbb{E}[\omega] = \int \omega \, dF(\omega)$; the model's
type law $G$ and sender's weight $\rho$ are arbitrary and do not enter the statement. Let
$\pi : [0, 1] \times [0, 1] \to [0, 1]$ be a measurable persuasion mechanism, which recommends
acting with probability $\pi(\omega, \hat r)$ in state $\omega$ after the report $\hat r$. For
types $r, \hat r \in [0, 1]$ and actions $a_0, a_1 \in \{0, 1\}$, let

$$
U_\pi(r, \hat r, a_0, a_1) = \int \big( a_0 (1 - \pi(\omega, \hat r)) + a_1 \pi(\omega, \hat r)
\big) (\omega - r) \, dF(\omega),
$$

let $U_\pi(r) = U_\pi(r, r, 0, 1)$ and $q_\pi(\hat r) = \int \pi(\omega, \hat r) \, dF(\omega)$, and
call $\pi$ incentive compatible if $U_\pi(r, \hat r, a_0, a_1) \le U_\pi(r)$ for all
$r, \hat r \in [0, 1]$ and $a_0, a_1 \in \{0, 1\}$. Then $\pi$ is incentive compatible if and only
if

1. $q_\pi$ is nonincreasing on $[0, 1]$;
2. $U_\pi(r) = \int_r^1 q_\pi(s) \, ds$ for every $r \in [0, 1]$, the integral of $q_\pi$ over
   $[r, 1]$ with respect to Lebesgue measure;
3. $U_\pi(0) = \mathbb{E}[\omega]$.

Source: [A. Kolotilin, T. Mylovanov, A. Zapechelnyuk and M. Li, *Persuasion of a privately
informed receiver* (Section 2.2, Lemma 1, with its proof in the Appendix)][kolotilin2017persuasion].
-/
public theorem_wanted incentiveCompatible_iff (S : Setup) (π : Mechanism) :
    let D := ❰persuasionMechanism❱ S
    D.val.IncentiveCompatible π ↔
      Antitone (D.val.interimAction π) ∧
        (∀ r : I, D.val.interimUtility π r = ∫ s in Icc r 1, D.val.interimAction π s) ∧
        D.val.interimUtility π 0 = D.val.stateMean

end WantedExt.Economics.IncentiveCompatiblePersuasionWanted

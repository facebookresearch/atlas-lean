/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.Reductions

/-!
# Threshold classes indexed by computably enumerable sets

For the standard numbering $(\varphi_j)_{j \in \mathbb{N}}$ of the partial computable functions and
the sets $W_j$ of inputs on which $\varphi_j$ halts, the threshold family is the sequence of
classes $\mathcal{T}_j = \{h_i : i \in W_j\} \cup \{h_\omega\}$ of hypotheses
$\mathbb{N} \to \{0, 1\}$,
where $h_i(x) = 1$ exactly for $x < i$ and $h_\omega$ is constantly $1$
(`Cslib.MachineLearning.PACLearning.thresholdHypothesis`,
`Cslib.MachineLearning.PACLearning.constantOneHypothesis`,
`Cslib.MachineLearning.PACLearning.thresholdFamily`).

## References

* [Tom F. Sterkenburg, *On characterizations of learnability with computable learners* (COLT
  2022, PMLR 178, §2.2, numbering of partial computable functions; §4.1, enumeration of computably
  enumerable sets; §4.2, proof of Proposition 16, PDF p. 12)][sterkenburg2022computable]
  (not read; unverified).
-/

@[expose] public section

namespace Cslib.MachineLearning.PACLearning

open Nat.Partrec Cslib.Decidability

/-- **Threshold hypothesis.** For a natural number $i$, the hypothesis
$h_i : \mathbb{N} \to \{0, 1\}$ with $h_i(x) = 1$ for $x < i$ and $h_i(x) = 0$ for $x \ge i$.
The values $1$ and $0$ are written as the Booleans true and false; this encoding is introduced
here.

Source: [Tom F. Sterkenburg, *On characterizations of learnability with computable learners* (COLT
2022, PMLR 178, §2.2, numbering of partial computable functions; §4.1, enumeration of computably
enumerable sets; §4.2, proof of Proposition 16, PDF p. 12)][sterkenburg2022computable] (not read;
unverified). -/
def thresholdHypothesis (i : ℕ) (x : ℕ) : Bool :=
  decide (x < i)

/-- **Constant one hypothesis.** The hypothesis $h_\omega : \mathbb{N} \to \{0, 1\}$ with
$h_\omega(x) = 1$ for every $x$. The value $1$ is written as the Boolean true; this encoding is
introduced here.

Source: [Tom F. Sterkenburg, *On characterizations of learnability with computable learners* (COLT
2022, PMLR 178, §2.2, numbering of partial computable functions; §4.1, enumeration of computably
enumerable sets; §4.2, proof of Proposition 16, PDF p. 12)][sterkenburg2022computable] (not read;
unverified). -/
def constantOneHypothesis (_x : ℕ) : Bool :=
  true

/-- **Threshold family.** For the standard numbering $(\varphi_j)_{j \in \mathbb{N}}$ of the partial
computable functions on $\mathbb{N}$ and the set $W_j$ of inputs on which $\varphi_j$ halts, the
threshold family is the sequence of classes
$\mathcal{T}_j = \{h_i : i \in W_j\} \cup \{h_\omega\}$, $j \in \mathbb{N}$, where $h_i(x) = 1$
exactly for $x < i$ and $h_\omega$ is constantly $1$. The constant one hypothesis is included
even when $W_j$ is empty.

The standard numbering is the enumeration of the partial recursive codes by natural numbers;
this choice is introduced here.

Source: [Tom F. Sterkenburg, *On characterizations of learnability with computable learners* (COLT
2022, PMLR 178, §2.2, numbering of partial computable functions; §4.1, enumeration of computably
enumerable sets; §4.2, proof of Proposition 16, PDF p. 12)][sterkenburg2022computable] (not read;
unverified). -/
def thresholdFamily (j : ℕ) : Set (ℕ → Bool) :=
  {h | ∃ i, Halts (Denumerable.ofNat Code j, i) ∧ h = thresholdHypothesis i} ∪
    {constantOneHypothesis}

end Cslib.MachineLearning.PACLearning

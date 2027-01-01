/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.InformationTheory.StationaryEntropyRate

/-!
# Perfect resolvability by three conditional independence tests

Let $Y$ and $Z$ be countable-valued random variables of finite entropy. They are *perfectly
resolvable* when their joint law extends by a countable-valued variable $X$ of finite entropy
that is almost surely a function of each of $Y$ and $Z$, with $Y$ and $Z$ conditionally
independent given $X$. The wanted statement `perfectlyResolvable_iff_exists_condIndep`
characterizes this by an extension with a countable-valued variable $U$ of finite entropy such
that each pair of $Y, Z, U$ is conditionally independent given the third.

Random variables are described by their joint law, a probability mass function, and conditional
independence by factorization of the conditional joint law at every conditioning value of
positive probability.

## References

* [C. T. Li, *The undecidability of conditional affine information inequalities and conditional
  independence implication with a binary constraint* (Section V-B, proof of Theorem 4,
  p. 15)][li2022undecidabilityaffinearxiv]
-/

@[expose] public section

set_option autoImplicit false

namespace InformationTheory
namespace PerfectResolvability

open scoped ENNReal

/-- **Conditional independence of discrete random variables.** Let $q$ be a probability mass
function on a type $\Omega$, and let $A, B, C$ be functions on $\Omega$, read as random variables
under $q$. Then $A$ and $B$ are conditionally independent given $C$ when, at every value $c$ with
$P(C = c) > 0$, the conditional joint law of $(A, B)$ given $C = c$ factors into its conditional
marginals, written without division: for all values $a, b$,
$$P(A = a, B = b, C = c) \, P(C = c) = P(A = a, C = c) \, P(B = b, C = c).$$
This factorization form is this definition's convention. -/
def CondIndep {Ω α β γ : Type*} (q : PMF Ω) (A : Ω → α) (B : Ω → β) (C : Ω → γ) : Prop :=
  ∀ c, q.toOuterMeasure {ω | C ω = c} ≠ 0 → ∀ a b,
    q.toOuterMeasure {ω | A ω = a ∧ B ω = b ∧ C ω = c} * q.toOuterMeasure {ω | C ω = c} =
      q.toOuterMeasure {ω | A ω = a ∧ C ω = c} * q.toOuterMeasure {ω | B ω = b ∧ C ω = c}

/-- **Perfectly resolvable pair.** Let $p$ be the joint law of a pair $(Y, Z)$ of random
variables with values in types $\alpha$ and $\beta$. A variable $X$ resolves $(Y, Z)$ when $X$ is
almost surely a function of $Y$ and also almost surely a function of $Z$, and $Y$ and $Z$ are
conditionally independent given $X$. The pair is perfectly resolvable when its joint law extends
by such an $X$: there are a countable type $\gamma$ in `Type` and a joint law $q$ of $(Y, Z, X)$
on $\alpha \times \beta \times \gamma$ whose marginal on $(Y, Z)$ is $p$, under which $X$ has
finite entropy, $X = f(Y)$ and $X = g(Z)$ almost surely for some functions $f$ and $g$, and $Y$
and $Z$ are conditionally independent given $X$.

Sources: [C. T. Li, *The undecidability of conditional affine information inequalities and
conditional independence implication with a binary constraint* (Section V-B, proof of Theorem 4,
p. 15)][li2022undecidabilityaffinearxiv], the definition of perfect resolvability, which the
source attributes to V. M. Prabhakaran and M. M. Prabhakaran, *Assisted common information with
an application to secure two-party sampling*, IEEE Transactions on Information Theory 60 (2014),
no. 6, 3413–3434 (not read; unverified), with the conditions written
$I(Y; Z \mid X) = H(X \mid Y) = H(X \mid Z) = 0$, and (Section II, p. 3, and
Section III, p. 4) discrete random variables with finite entropies and an existential variable
read as an extension of the joint law; refereed version: [C. T. Li, *The undecidability of
conditional affine information inequalities and conditional independence implication with a
binary constraint*, IEEE Transactions on Information Theory 68 (2022), no. 12,
7685–7701][li2022undecidability] (not read; unverified). Writing the conditions as a
factorization and as almost sure functions, and taking the values of $X$ in a countable type in
`Type`, are this definition's convention. -/
def PerfectlyResolvable {α β : Type} (p : PMF (α × β)) : Prop :=
  ∃ (γ : Type) (_ : Countable γ) (q : PMF (α × β × γ)),
    q.map (fun t => (t.1, t.2.1)) = p ∧
    entropyBits (q.map fun t => t.2.2) ≠ ∞ ∧
    (∃ f : α → γ, q.toOuterMeasure {t | t.2.2 ≠ f t.1} = 0) ∧
    (∃ g : β → γ, q.toOuterMeasure {t | t.2.2 ≠ g t.2.1} = 0) ∧
    CondIndep q (fun t => t.1) (fun t => t.2.1) (fun t => t.2.2)

/-- **Three disjoint conditional independence tests characterize perfect resolvability.** Let $p$
be the joint law of a pair $(Y, Z)$ of random variables with values in countable types $\alpha$
and $\beta$, and suppose that $Y$ and $Z$ have finite entropy. Then $(Y, Z)$ is perfectly
resolvable if and only if its joint law extends by a variable $U$ with $D(Y, Z, U)$, that is,
each pair of $Y, Z, U$ is conditionally independent given the remaining variable: there are a
countable type $\gamma$ in `Type` and a joint law $q$ of $(Y, Z, U)$ on
$\alpha \times \beta \times \gamma$ whose marginal on $(Y, Z)$ is $p$, under which $U$ has finite
entropy, $Y$ and $Z$ are conditionally independent given $U$, $Z$ and $U$ are conditionally
independent given $Y$, and $U$ and $Y$ are conditionally independent given $Z$. The three tests
use three distinct variable positions each, whether or not some of the variables agree almost
surely.

The finite-entropy hypotheses on $Y$ and $Z$ are the source's setting and are kept, although the
following argument, derived here, does not use them. The forward direction takes $U = X$, whose
entropy is finite by definition. In the converse, $X$ can be taken to be the common part $G$ of
$Y$ and $Z$, the connected component of $(Y, Z)$ in the bipartite graph of pairs of positive
probability. It is a function of $Y$ and of $Z$, so conditional independence of $Y$ and $Z$ given
$U$ makes $G$ conditionally independent of itself given $U$, hence almost surely a function of
$U$; its entropy is therefore at most the entropy of $U$, which is finite.

Sources: [C. T. Li, *The undecidability of conditional affine information inequalities and
conditional independence implication with a binary constraint* (Section V-B, proof of Theorem 4,
p. 15)][li2022undecidabilityaffinearxiv], the equivalence of $\mathrm{RES}(Y, Z)$ with
$\exists U : \mathrm{RES3}(Y, Z, U)$, and (Section II, p. 3, and Section III, p. 4) discrete
random variables with finite entropies and an existential variable read as an extension of the
joint law; refereed version: [C. T. Li, *The undecidability of conditional affine information
inequalities and conditional independence implication with a binary constraint*, IEEE
Transactions on Information Theory 68 (2022), no. 12, 7685–7701][li2022undecidability]
(not read; unverified). Writing conditional independence as a factorization of conditional laws,
rather than as a vanishing conditional mutual information, and taking the values of $U$ in a
countable type in `Type`, are this statement's convention.

Source claims: the source takes $U = X$ for the forward direction. For the converse it invokes
the double Markov property to obtain a variable $V$ that is a function of $Y$ and of $Z$ with
$(Y, Z)$ conditionally independent of $U$ given $V$, and then takes $X = V$ (Section V-B, proof
of Theorem 4, p. 15). -/
theorem_wanted perfectlyResolvable_iff_exists_condIndep {α β : Type} [Countable α] [Countable β]
    (p : PMF (α × β)) (_hY : entropyBits (p.map Prod.fst) ≠ ∞)
    (_hZ : entropyBits (p.map Prod.snd) ≠ ∞) :
    PerfectlyResolvable p ↔
      ∃ (γ : Type) (_ : Countable γ) (q : PMF (α × β × γ)),
        q.map (fun t => (t.1, t.2.1)) = p ∧
        entropyBits (q.map fun t => t.2.2) ≠ ∞ ∧
        CondIndep q (fun t => t.1) (fun t => t.2.1) (fun t => t.2.2) ∧
        CondIndep q (fun t => t.2.1) (fun t => t.2.2) (fun t => t.1) ∧
        CondIndep q (fun t => t.2.2) (fun t => t.1) (fun t => t.2.1)

end PerfectResolvability
end InformationTheory

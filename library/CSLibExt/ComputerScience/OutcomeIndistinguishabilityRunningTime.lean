/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Classes
public import CSLibExt.ComputerScience.OutcomeIndistinguishability

/-!
# Running times in outcome indistinguishability

For finite sets of bitstrings `X d`, one for each `d : ℕ`, three predicates say that one algorithm
computes a family indexed by `d` within a time bound.

* `IsExpTimeSampleable`: the family of distributions on `X d × {0, 1}` is sampled in time
  `exp(poly(d))`.
* `IsPolyTimeDistinguisherFamily`: one randomized oracle algorithm, given the index of the
  distinguisher, runs the oracle-access distinguishers for one individual–outcome pair, in time
  `poly(d)` when `X d ⊆ {0, 1}ᵈ` and their number is polynomially bounded.
* `IsPolyTimePredictor`: a randomized algorithm with error probability at most `1/3` computes the
  predictions, in time `poly(d)` when `X d ⊆ {0, 1}ᵈ`.

Polynomial time is `MetaMathlibExt.ComplexityTheory.IsPolyTime`, and oracle algorithms are run by
`Cslib.Complexity.Classes.evalOracle`.

Source: C. Dwork, M. P. Kim, O. Reingold, G. N. Rothblum and G. Yona, *Outcome
Indistinguishability*, STOC 2021, arXiv:2011.13426, Theorem 6 (Section 1.2) and Corollary 6.11
(Section 6.3) (not read; unverified).
-/

@[expose] public section

namespace Cslib.Crypto.OutcomeIndistinguishability

open Cslib.Complexity.Classes
open Cslib.Probability.PMF (uniformOfFintype)
open MetaMathlibExt.BitstringEncoding (bitEncode)
open MetaMathlibExt.ComplexityTheory (IsPolyTime)

/-- **Distributions sampleable in exponential time.** For each $d \in \mathbb{N}$ let $X_d$ be a
finite set of bitstrings and $D_d$ a probability distribution on $X_d \times \{0,1\}$. The family
$(D_d)$ can be sampled in time $\exp(\mathrm{poly}(d))$ when there are a polynomial $s$ with
natural-number coefficients and a polynomial-time computable function $S$ from pairs of bitstrings
to pairs of a bitstring and a bit such that, for every $d$ and for $r$ uniformly random in
$\{0,1\}^{2^{s(d)}}$, the pair $S(1^d, r)$ has the distribution $D_d$. Here $1^d$ is the string of
$d$ ones. -/
def IsExpTimeSampleable {X : ℕ → Finset (List Bool)} (D : (d : ℕ) → PMF (X d × Bool)) : Prop :=
  ∃ (s : Polynomial ℕ) (S : List Bool × List Bool → List Bool × Bool), IsPolyTime S ∧
    ∀ d, (uniformOfFintype (Fin (2 ^ s.eval d) → Bool)).map
        (fun r => S (List.replicate d true, List.ofFn r)) =
      (D d).map fun z => ((z.1 : List Bool), z.2)

/-- **Distinguishers running in polynomial time with oracle access.** For each $d \in \mathbb{N}$
let $X_d$ be a finite set of bitstrings, $m(d)$ a natural number and $A_{d,0}, \dots, A_{d,m(d)-1}$
oracle-access distinguishers for one individual–outcome pair $(x, y) \in X_d \times \{0,1\}$. They
run in time $\mathrm{poly}(d)$ when there are polynomials $c$, $q$ and $t$ with natural-number
coefficients and polynomial-time computable functions $\mathrm{next}$ and $\mathrm{final}$ such
that, for all $d$, $i < m(d)$, $(x, y)$ and every oracle $O : \{0,1\}^* \to [0,1]$, the output bit
of $A_{d,i}$ on $(x, y)$ with the restriction of $O$ to $X_d$ as its oracle has the same law as the
output of the following algorithm.

It draws $r \in \{0,1\}^{c(d)}$ uniformly at random and lets $w$ be the bitstring encoding of
$(x, y, i, r)$. Starting from the empty history $h$, it runs $q(d)$ rounds; in each round it
computes the query $u = \mathrm{next}(w, h)$, and if $|u| \le d$ it appends
$(u, \lfloor 2^{t(d)} O(u) \rfloor)$ to $h$, while otherwise it skips all remaining rounds. Finally
it outputs $\mathrm{final}(w, h)$.

So the algorithm reads each answer rounded down to $t(d)$ binary digits, and when
$X_d \subseteq \{0,1\}^d$ and $m$ is polynomially bounded its total running time is polynomial in
$d$. One algorithm runs all the distinguishers, for every $d$ and $i$. Since $A_{d,i}$ sees $O$ only
on $X_d$, the law of the algorithm's output does not depend on the values of $O$ outside $X_d$. -/
def IsPolyTimeDistinguisherFamily {X : ℕ → Finset (List Bool)} {m : ℕ → ℕ}
    (A : (d : ℕ) → Fin (m d) → Distinguisher (X d) 0 1 .oracleAccess) : Prop :=
  ∃ (c q t : Polynomial ℕ) (next : List Bool × List (List Bool × ℕ) → List Bool)
    (final : List Bool × List (List Bool × ℕ) → Bool), IsPolyTime next ∧ IsPolyTime final ∧
    ∀ (d : ℕ) (i : Fin (m d)) (z : Batch (X d) 1) (O : List Bool → unitInterval),
      runDistinguisher (fun x : X d => O x) Fin.elim0 .oracleAccess (A d i) z =
        (uniformOfFintype (Fin (c.eval d) → Bool)).map fun r =>
          evalOracle d next final (fun u => ⌊2 ^ t.eval d * (O u : ℝ)⌋₊)
            (bitEncode (((z 0).1 : List Bool), (z 0).2, (i : ℕ), List.ofFn r)) (q.eval d) []

/-- **Predictors running in polynomial time.** For each $d \in \mathbb{N}$ let $X_d$ be a finite set
of bitstrings and $p_d : X_d \to [0,1]$ a predictor. The family $(p_d)$ runs in time
$\mathrm{poly}(d)$ when there are a polynomial $c$ with natural-number coefficients and a
polynomial-time computable function $F$ from pairs of bitstrings to pairs of natural numbers such
that, for every $d$ and every $x \in X_d$, at least two thirds of the strings $r \in \{0,1\}^{c(d)}$
satisfy $a / b = p_d(x)$ for $(a, b) = F(x, r)$, where $a / 0 = 0$.

So a randomized algorithm computes the predictions, which are rational numbers written as
fractions, with error probability at most $1/3$; a deterministic algorithm is one that ignores its
random string $r$. For $X_d \subseteq \{0,1\}^d$ its running time is polynomial in $d$. -/
def IsPolyTimePredictor {X : ℕ → Finset (List Bool)} (p : (d : ℕ) → X d → unitInterval) : Prop :=
  ∃ (c : Polynomial ℕ) (F : List Bool × List Bool → ℕ × ℕ), IsPolyTime F ∧
    ∀ (d : ℕ) (x : X d),
      3 * Set.ncard {r : Fin (c.eval d) → Bool |
        ((F (x, List.ofFn r)).1 : ℝ) / (F (x, List.ofFn r)).2 = p d x} ≥ 2 * 2 ^ c.eval d

end Cslib.Crypto.OutcomeIndistinguishability

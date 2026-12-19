/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Decidability.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Basic.Real.Basic
public import MathlibExt.Logic.PolynomialTermination

/-!
# Undecidability of termination by linear and polynomial interpretations

Target statement for the undecidability of proving termination of finite term rewriting systems by
linear interpretations over $\mathbb{N}$ (even for one-rule systems, and even restricted to
one-rule systems that are polynomially terminating over $\mathbb{N}$) and by strictly monotone
polynomial interpretations over $\mathbb{Q}$ and $\mathbb{R}$.

## References

- [F. Mitterwallner, A. Middeldorp and R. Thiemann, *Linear Termination over $\mathbb{N}$ is
  Undecidable*, arXiv:2307.14805v1 (§2, Definition 4, Theorem 5, Corollaries 6 and 8, pp. 2–3;
  §3, Definition 11, Theorem 12 and Corollary 13, pp. 5–6)][mitterwallner2023linear]; later
  refereed version in *Proceedings of the 39th Annual ACM/IEEE Symposium on Logic in Computer
  Science (LICS 2024)*, ACM, 2024, pp. 1–12, doi:10.1145/3661814.3662081 (not read; unverified).
- [F. Neurauter and A. Middeldorp, *Polynomial Interpretations over the Natural, Rational and Real
  Numbers Revisited*, *Logical Methods in Computer Science* 10(3:22), 2014 (§2, Definitions 2.1,
  2.2, 2.4, 2.7 and 2.8, pp. 4–5)][neurauter2014polynomial].
-/

@[expose] public section

namespace MathlibExt.Logic.PolynomialTermination

open Cslib.Decidability

/-- **Termination by linear interpretations over `ℕ` and by polynomial interpretations over `ℚ` and
`ℝ` is undecidable.** Represent a finite term rewriting system over a finite signature as an
`EncodedTRS` (an arity list $a_0, \dots, a_{m-1}$ together with a finite list of rules whose left-
and right-hand sides are postfix token lists over $\mathbb{N} \oplus \mathbb{N}$ for variables in
$\mathbb{N}$ and symbol indices $0, \dots, m - 1$), equipped with the standard primitive-recursive
encoding of its pair of lists. An encoding is valid when every rule decodes to a pair of terms
whose rule set is a legal term rewriting system (no left-hand side is a variable and every variable
occurring on a right-hand side also occurs on the corresponding left-hand side). A predicate on
encoded systems is decided by a multi-stack Turing machine (`TM2Decidable`) when some multi-stack
machine computes a total function $f : \mathbb{N} \to \mathbb{N}$ on binary representations such
that $f(\mathrm{encode}(E)) = 1$ if and only if the predicate holds of $E$.

A linear interpretation over $\mathbb{N}$ assigns to each $k$-ary function symbol $f$ a function
$f_{\mathbb{N}}(x_1, \dots, x_k) = f_0 + f_1 x_1 + \dots + f_k x_k$ with $f_0 \in \mathbb{N}$ and
$f_1, \dots, f_k \in \mathbb{N}_{\ge 1}$, and proves termination of $R$ if $[\ell]_{\mathbb{N}} >
[r]_{\mathbb{N}}$ for every rule $\ell \to r$ of $R$ and every assignment of natural numbers to
the variables. A polynomial interpretation over $\mathbb{N}$ assigns to each $k$-ary symbol $f$ a
polynomial $f_{\mathbb{N}} \in \mathbb{Z}[x_1, \dots, x_k]$ mapping $\mathbb{N}^k$ into
$\mathbb{N}$ and strictly monotone in every argument for the standard order on $\mathbb{N}$,
proving termination of $R$ if $[\ell]_{\mathbb{N}} > [r]_{\mathbb{N}}$ for every rule and every
natural-number assignment. For $D \in \{\mathbb{Q}, \mathbb{R}\}$, a strictly monotone polynomial
interpretation over $D$ consists of a positive $\delta \in D$ and polynomials $f_D \in
D[x_1, \dots, x_k]$ mapping $D_{\ge 0}^k$ into $D_{\ge 0}$ that are strictly monotone in every
argument for $x >_\delta y \iff x - y \ge \delta$, proving termination of $R$ if $[\ell]_D -
[r]_D \ge \delta$ for every rule and every assignment in $D_{\ge 0}$.

Then all four undecidability claims hold (each stated as a promise problem: a total multi-stack
Turing machine's answers on invalid or excluded encodings are unconstrained):

1. no multi-stack Turing machine decides a predicate agreeing with linear termination over
   $\mathbb{N}$ on all valid encoded term rewriting systems whose rule list has length $1$;
2. no multi-stack Turing machine decides a predicate agreeing with linear termination over
   $\mathbb{N}$ on all valid encoded term rewriting systems whose rule list has length $1$ and
   that are polynomially terminating over $\mathbb{N}$;
3. no multi-stack Turing machine decides a predicate agreeing with polynomial termination over
   $\mathbb{Q}$ on all valid encoded finite term rewriting systems;
4. no multi-stack Turing machine decides a predicate agreeing with polynomial termination over
   $\mathbb{R}$ on all valid encoded finite term rewriting systems.

The source leaves the signature representation, variable set, and encoding of finite term
rewriting systems implicit; this statement fixes variables $\mathbb{N}$, finite arity lists,
postfix token encodings, and multi-stack Turing machine decidability (`TM2Decidable`).

Sources:
- [F. Mitterwallner, A. Middeldorp and R. Thiemann, *Linear Termination over $\mathbb{N}$ is
  Undecidable*, arXiv:2307.14805v1 (§2, Definition 4, Theorem 5, Corollaries 6 and 8, pp. 2–3,
  for parts 1 and 2; §3, Definition 11, Theorem 12 and Corollary 13, pp. 5–6, for parts 3 and
  4)][mitterwallner2023linear]; later refereed version in *Proceedings of the 39th Annual
  ACM/IEEE Symposium on Logic in Computer Science (LICS 2024)*, ACM, 2024, pp. 1–12,
  doi:10.1145/3661814.3662081 (not read; unverified).
- [F. Neurauter and A. Middeldorp, *Polynomial Interpretations over the Natural, Rational and Real
  Numbers Revisited*, *Logical Methods in Computer Science* 10(3:22), 2014 (§2, Definitions 2.1,
  2.2, 2.4, 2.7 and 2.8, pp. 4–5, for the definitions of polynomial interpretations over
  $\mathbb{N}$, $\mathbb{Q}$ and $\mathbb{R}$)][neurauter2014polynomial]. -/
public theorem_wanted termination_by_linear_and_polynomial_interpretations_undecidable :
    (¬ ∃ q : EncodedTRS → Prop, TM2Decidable q ∧
      ∀ E : EncodedTRS, E.IsValid → E.rules.length = 1 →
        (q E ↔ LinearTerminatingNat E.ruleSet)) ∧
    (¬ ∃ q : EncodedTRS → Prop, TM2Decidable q ∧
      ∀ E : EncodedTRS, E.IsValid → E.rules.length = 1 →
        PolyTerminatingNat E.ruleSet →
        (q E ↔ LinearTerminatingNat E.ruleSet)) ∧
    (¬ ∃ q : EncodedTRS → Prop, TM2Decidable q ∧
      ∀ E : EncodedTRS, E.IsValid →
        (q E ↔ PolyTerminatingOver ℚ E.ruleSet)) ∧
    (¬ ∃ q : EncodedTRS → Prop, TM2Decidable q ∧
      ∀ E : EncodedTRS, E.IsValid →
        (q E ↔ PolyTerminatingOver ℝ E.ruleSet))

end MathlibExt.Logic.PolynomialTermination

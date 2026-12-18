# Solution sets of constrained trace equations are EDT0L

For a constrained equation over a fixed free partially commutative monoid with involution, a rational set of endomorphisms computed in nondeterministic quasi-linear space describes exactly all solution tuples.

Fix a finite resource set $\mathcal R$ whose size is treated as constant. Let $(A\cup\mathcal X,\rho)$ be a finite resource alphabet with involution, let $\mathcal X=\{X_1,\ldots,X_k\}$, and let $(U,V,\mu)$ be a [trace equation with recognizable constraints](trace-equations-with-constraints.md), with input size $n$. There is a nondeterministic algorithm using $O(n\log n)$ bits of space that computes an alphabet $C\supseteq A$ of size $O(n)$, distinguished constants $c_1,\ldots,c_k\in C$, and a trim nondeterministic finite automaton $\mathcal A$. The automaton accepts a rational set $L(\mathcal A)$ of $A$-endomorphisms of $C^*$ that respect the involution, and every accepted $h$ satisfies $h(C^*)\subseteq A^*$. If $\pi:A^*\to M(A,\rho)$ is the canonical projection, then

$$
\{(\pi h(c_1),\ldots,\pi h(c_k)):h\in L(\mathcal A)\}
=
\{(\sigma(X_1),\ldots,\sigma(X_k)):\sigma\text{ solves }(U,V,\mu)\text{ in }M(A,\rho)\}.
$$

The involution-respecting endomorphism representation is supplied directly by the journal construction, which allows self-involuting letters. It is not obtained by composing with the non-involutive decoding morphism discussed in the [preprocessing page](self-involuting-constants-can-be-eliminated-from-trace-equations.md).

Here an [EDT0L](edt0l-language.md) set of tuples means precisely this rational-control-of-endomorphisms representation, with one distinguished seed $c_i$ for each coordinate. The tuple is not being identified with an unseparated concatenation of its coordinates.

The equation is solvable if and only if $\mathcal A$ accepts a nonempty set, and it has infinitely many solution tuples if and only if $\mathcal A$ has a directed cycle. Both conditions are testable in the same $O(n\log n)$ nondeterministic space bound.

This statement applies directly to resource monoids, where two letters commute exactly when their resource sets are disjoint and $\rho(\bar a)=\rho(a)$. The [resource representation of trace equations](trace-equations-with-constraints.md) realizes every fixed finite independence alphabet compatible with the involution, so the EDT0L conclusion covers equations over every fixed free partially commutative monoid with involution. The $O(n\log n)$ bound is not a uniform claim for an independence alphabet or resource set that grows with the input: the uniform journal theorem uses space $2^{O(|\mathcal R|^2)}n\log(n|N|)$ for its admissible finite constraint monoid $N$. When $\mathcal R$ or the constant alphabet is fixed, this becomes $n\log(n|N|)$, which is $O(n\log n)$ under the finite-constraint representation convention above. If all letters share one resource, no distinct letters commute and this specializes to equations over a free monoid with involution.

## Remarks

The source's claims beyond the statement above. “Theorem 1 generalizes to systems of equations.” (ICALP 2016, immediately after Theorem 1.) The journal version proves the system form as Theorem 21.

## Depends on

- [Trace equations with recognizable constraints](trace-equations-with-constraints.md)
- [EDT0L language](edt0l-language.md)

## Proof depends on

None.

## Expansion

The general involution claim above follows the journal construction directly, not the conference paper's marker-normalized route. A ready expansion needs pages for the journal's standard extended equations with self-involuting letters, its substitution and compression arcs and involution-preserving transducer, the soundness of those arcs, the pre-cutoff path and size bound of Corollary 131, the completeness argument leading to a semi-final state, and the final EDT0L and directed-cycle conclusions of Theorem 21. The [conference preprocessing](self-involuting-constants-can-be-eliminated-from-trace-equations.md), [initial trace](initial-trace-encodes-a-constrained-trace-equation.md) and [conference automaton](trace-equation-solution-automaton.md) remain background for the separate 2016 route; they are not proof prerequisites for the journal theorem stated here.

## Sources

- Volker Diekert, Artur Jeż, Manfred Kufleitner, "Solutions of Word Equations over Partially Commutative Structures", ICALP 2016, LIPIcs 55, Article 127 (2016), https://doi.org/10.4230/LIPIcs.ICALP.2016.127, Theorem 1 (monoid version), with Sections 3--4 for the construction
- Volker Diekert, Artur Jeż, Manfred Kufleitner, Alexander Thumm, "Solutions of word equations over partially commutative structures", International Journal of Algebra and Computation (2026), https://doi.org/10.1142/S0218196726500402; read as arXiv:1603.02966v4, https://arxiv.org/abs/1603.02966v4, Definition 3, Theorem 21, Corollary 22 and Corollary 30

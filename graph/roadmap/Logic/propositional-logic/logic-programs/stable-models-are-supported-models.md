# Stable models are supported models

Let $P$ be a [finite ground normal logic program](normal-logic-program.md) with atoms labelled by natural numbers. Every finite set $M$ of atoms that is a [stable model](../../../TheoryOfComputation/np-completeness/satisfiability/stable-model-existence/is-stable-model.md) of $P$ is a [supported model](supported-models.md) of $P$: it satisfies every rule of $P$, and each atom in $M$ is the head of a rule of $P$ whose positive body is contained in $M$ and whose negative body is disjoint from $M$.

The converse fails: for any atom $p$, the one-rule program $p \leftarrow p$ has the supported model $\{p\}$, which is not stable.

## Sources

- V. Lifschitz, "Foundations of logic programming", in G. Brewka (ed.), *Principles of Knowledge Representation*, CSLI Publications, 1996, pp. 69–127, <https://www.cs.utexas.edu/~vl/papers/flp.ps>, Propositions 3.2 (every answer set is closed under the program, that is, a model) and 3.3 (every consistent answer set is supported by the program), p. 25; by Section 3.8, p. 36, every answer set of a normal program is a consistent set of atoms.
- P. Hitzler, *Operator-based semantics for logic programs*, lecture notes, TU Dresden, winter semester 2004/05, <https://people.cs.ksu.edu/~hitzler/topics/teaching/ws04/plecture.pdf>, Theorem 2.22(i) and Program 2.20, with Theorem 2.25(ii) (stable models in the sense of Definition 2.21 are exactly the fixed points of the Gelfond–Lifschitz operator).

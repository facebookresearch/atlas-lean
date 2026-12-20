# The theory of the primitive recursive m-degrees of computable sets is hereditarily undecidable

The first-order theory of the upper semilattice of primitive recursive $m$-degrees of computable sets other than $\emptyset$ and $\mathbb{N}$ is hereditarily undecidable: every set of sentences of its language that contains all valid sentences and is contained in the theory is undecidable.

For $A, B \subseteq \mathbb{N}$, $A$ is *primitively recursively $m$-reducible* to $B$, written $A \le^{pr}_m B$, if some primitive recursive function $f$ satisfies $x \in A \iff f(x) \in B$ for all $x$. The induced equivalence classes of computable sets, other than those of $\emptyset$ and $\mathbb{N}$, form the
*primitive recursive $m$-degrees* $\mathbf{C}^{pr}_m$, a distributive upper semilattice under the order induced by $\le^{pr}_m$ and the join induced by $A \oplus B$. A theory $T$ in a first-order language $L$ is *hereditarily undecidable* if every set $X$ of $L$-sentences with $\{\text{valid } L\text{-sentences}\} \subseteq X \subseteq T$ is undecidable (Nies, p. 684); $X$ need not be deductively closed, so in particular every subtheory of $T$ in the language $L$ is undecidable.

**Theorem (Kalmurzayev, Bazhenov and Iskakov).** The first-order theory of $\mathbf{C}^{pr}_m$ in the language of upper semilattices, with the partial order and the join, is hereditarily undecidable (Theorem 1 of the source).

It follows the outline of undecidability results of Downey and Nies for degree structures of low complexity time classes.

## Depends on

- [Complete theory of a first-order structure](../../Logic/first-order-logic/theory-of-structure.md)
- [Decidability by multi-stack machines](../computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Quotient set: the set of equivalence classes](../../SetTheory/sets-functions-relations/quotient-set.md)
- [Partially ordered set](../../Order/ordered-sets/preorders-partial-orders-and-bounds/partial-order.md)
- [Least upper bound of a subset](../../Order/ordered-sets/preorders-partial-orders-and-bounds/supremum.md)

## Proof depends on

None.

## Expansion

A good expansion links pages for the following steps of the source's proof (Section 2), which follows the scheme of Downey and Nies. Throughout, $0$ is the least element of $\mathbf{C}^{pr}_m$, the degree of the primitive recursive sets other than $\emptyset$ and $\mathbb N$, and for degrees $b, c$ the condition $b \wedge c = 0$ abbreviates "$0$ is the only common lower bound of $b$ and $c$" (as in the proof of Lemma 3.5); both are definable from the order. The classes $\Sigma^0_n$ are those of the [arithmetical hierarchy](arithmetical-hierarchy/is-sigma.md).

- *Super pr-sparse sets.* A computable set $A$ is super pr-sparse via a strictly increasing computable function $f$ if $A$ is not primitive recursive, the graph of $f$ is primitive recursive, $A \subseteq \operatorname{range}(f)$ with $\chi_A(f(x))$ computable in at most $f(x+1)$ steps, and every primitive recursive function $p$ satisfies $f(n+1) > p(f(n))$ for all large $n$ (Definition 3.1). Such a set exists (Lemma 3.3).
- *The Boolean algebra $B(a)$.* For the degree $a$ of a super pr-sparse set, the complemented elements of the lower cone, $B(a) = \{b \in \mathbf{C}^{pr}_m : \exists c\,(b \wedge c = 0 \text{ and } b \vee c = a)\}$, form an effectively dense $\Sigma^0_2$-Boolean algebra (Proposition 3.2, through Lemmas 3.5 and 3.7).
- *The interpretation.* Every $\Sigma^0_2$-ideal $I$ of $B(a)$ is $\{x \in B(a) : x \le c_I\}$ for some degree $c_I \le a$ (Lemma 4.1). Conversely, for every degree $x \le a$, the trace $I_x = \{z \in B(a) : z \le x\}$ is a $\Sigma^0_2$-ideal of $B(a)$: it contains $0$ and is closed downwards and under joins (the join of $B(a)$ is that of $\mathbf{C}^{pr}_m$, Proposition 3.6), and its index set is $\Sigma^0_2$, since some primitive recursive reduction to a fixed set of degree $x$ is correct on every input; Nies states this converse for the same method on p. 685. So, with the parameter $a$, the lattice $I(B(a))$ of $\Sigma^0_2$-ideals of $B(a)$ is interpreted in $\mathbf{C}^{pr}_m$ by the domain formula $x \le a$ and the order formula $\forall z\,[\exists w\,(z \vee w = a \text{ and } z \wedge w = 0) \to (z \le x \to z \le y)]$ (Section 4). The order formula compares the traces $I_x = \{z \in B(a) : z \le x\}$ by inclusion; since $c_I$ is a representative and need not be unique, the formula is a preorder on $\{x : x \le a\}$, and $I(B(a))$ is interpreted as its quotient by the equivalence "the order formula holds in both directions", that is, equality of traces.
- *Nies's theorem.* For every $n \ge 1$ and every effectively dense $\Sigma^0_n$-Boolean algebra $B$ with $0 \ne 1$, the theory of the lattice of its $\Sigma^0_n$-ideals is hereditarily undecidable (Theorem 2 of the source, under the convention $n \ge 1$ of Section 2, from A. Nies, "Intervals of the lattice of computably enumerable sets and effective Boolean algebras", *Bulletin of the London Mathematical Society* 29(6), 683–692, 1997, which states hereditary undecidability in the sense of p. 684 above and assumes $0 \not\equiv 1$; the algebra $B(a)$ satisfies it, since $a \ne 0$ by Definition 3.1(a)).
- *Transfer through interpretations.* Hereditary undecidability passes from an interpreted structure to a structure that interprets it with parameters, which the source cites to Ershov, Lavrov, Taimanov and Taitslin (1965) and to Burris and Sankappanavar (1975).

## Sources

- B. S. Kalmurzayev, N. A. Bazhenov and A. M. Iskakov, "Undecidability of the degree structure of primitive recursive $m$-reducibility", *Journal of Logic and Computation* 35(4), article exae074, 2025, doi:10.1093/logcom/exae074; read in arXiv:2311.15253v1, titled "A note on the degree structure of primitive recursive m-reducibility": Theorem 1 with the definitions of Section 1, Theorem 2 (Nies) and the proof scheme in Section 2, Definition 3.1, Lemma 3.3, Proposition 3.2 and Lemmas 3.5 and 3.7 in Section 3, and Lemma 4.1 with the interpretation of Section 4.
- A. Nies, "Intervals of the lattice of computably enumerable sets and effective Boolean algebras", *Bulletin of the London Mathematical Society* 29(6), 683–692, 1997, doi:10.1112/S0024609397003548; read in the author's copy at <https://www.cs.auckland.ac.nz/~nies/papers_till_09/NiesIntervalsCEsets.pdf>: the definition of hereditary undecidability on p. 684, before (1); the converse that every trace is an ideal, after (3) on p. 685; Theorem 2.1 with Remark (1), and the convention $0 \not\equiv 1$, on p. 686.

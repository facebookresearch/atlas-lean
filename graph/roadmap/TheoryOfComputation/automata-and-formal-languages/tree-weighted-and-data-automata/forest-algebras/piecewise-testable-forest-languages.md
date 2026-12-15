# Piecewise testable forest languages

Simon's theorem says that a word language is piecewise testable exactly when its syntactic monoid is $\mathcal{J}$-trivial; for forests the right condition is an identity using a piece relation inside the forest algebra.

A forest $s$ is a *piece* of a forest $t$, written $s \preceq t$, if there is an injective map from the nodes of $s$ to the nodes of $t$ preserving labels, the ancestor relation and the forest order (the depth-first left-to-right order); equivalently, a piece is obtained by deleting nodes while keeping these relations. The relation extends to contexts, the hole being kept. A forest language $L$ is *piecewise testable* if for some $n$ membership of a forest in $L$ is determined by its set of pieces with at most $n$ nodes; equivalently, $L$ is a finite Boolean combination of languages $\{t : s \preceq t\}$, or a Boolean combination of existential first-order sentences over the ancestor and forest orders.

In a forest algebra $(H, V)$, write $v \preceq w$ for $v, w \in V$ if there are a morphism $\alpha \colon A^\Delta \to (H, V)$ and contexts $p \preceq q$ with $\alpha(p) = v$ and $\alpha(q) = w$. In a finite monoid let $\omega$ be a positive integer such that $m^\omega$ is idempotent for every element $m$.

**Theorem.** A forest language $L$ is piecewise testable if and only if its [syntactic forest algebra](syntactic-forest-algebra.md) satisfies

$$u^\omega v = u^\omega = v u^\omega \quad \text{for all } u, v \in V_L \text{ with } v \preceq u.$$

The relation $\preceq$ on a finite forest algebra can be computed in polynomial time, as the least relation closed under a few rules, so piecewise testability of a regular forest language is decidable.

The identity is strictly stronger than $\mathcal{J}$-triviality of $V_L$. For the language "every tree of the forest is of the form $aa$" the vertical monoid of the syntactic algebra is $\mathcal{J}$-trivial, but the language is not piecewise testable: for every $k$ the forests $k \cdot aa$ and $k \cdot aa + a$ have the same pieces with at most $k$ nodes, while only the first is in the language. The identity is equivalent to $\mathcal{J}$-triviality of $V$ together with the identity $vh + \omega \cdot vuh = \omega \cdot vuh = \omega \cdot vuh + vh$. In a finite forest algebra the piece relation on $V$ need not be transitive, unlike in the free algebra.

## Depends on

- [Syntactic forest algebra of a forest language](syntactic-forest-algebra.md)
- [Piecewise testable languages](../../automaton-minimization-and-algebraic-theory/varieties-and-algebraic-characterizations/piecewise-testable-languages.md)

## Proof depends on

- [Syntactic forest algebra of a forest language](syntactic-forest-algebra.md)
- [Piecewise testable languages](../../automaton-minimization-and-algebraic-theory/varieties-and-algebraic-characterizations/piecewise-testable-languages.md)

## Expansion

Needs pages for the piece relation on forests and contexts and for the piece relation inside a finite forest algebra (with Lemma 3.1 as a separate lemma). The proof of the hard direction (Section 4.2 of the source, Propositions 4.7 and 4.11 using fractals) is long and should be split into its own pages; the variants of Sections 5 and 6 (closest common ancestor, commutative and tree versions) are separate results.

## Sources

- M. Bojańczyk, L. Segoufin and H. Straubing, "Piecewise testable tree languages", *Logical Methods in Computer Science* 8(3:26), 2012, [doi:10.2168/LMCS-8(3:26)2012](https://doi.org/10.2168/LMCS-8%283%3A26%292012), published journal edition: Section 2 (pieces of forests, piecewise testable languages, Proposition 2.1 on Boolean combinations of existential sentences), Section 3 (idempotent powers, the piece relation in a forest algebra, its non-transitivity example, Lemma 3.1 and Corollary 3.2 on polynomial-time computation), Theorem 4.1 and Corollary 4.2 (the characterization and decidability), and Section 4.3 with Proposition 4.15 (the $aa$ example and the equivalent pair of identities).

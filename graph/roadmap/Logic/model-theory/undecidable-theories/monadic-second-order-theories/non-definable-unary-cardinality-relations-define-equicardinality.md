# A non-definable unary cardinality relation defines equicardinality

Let $\mathcal F$ be the set of finite subsets of $\mathbb N$. Weak monadic second-order (WMSO) formulas over $(\mathbb N, <)$ and its expansions have first-order variables ranging over $\mathbb N$ and set variables ranging over $\mathcal F$; a relation $R \subseteq \mathbb N^m \times \mathcal F^n$ is *definable* in a structure if some WMSO formula defines it there. If $R \subseteq \mathcal F$ is a unary [cardinality relation](cardinality-relations-on-finite-sets.md) that is not definable in $(\mathbb N, <)$, then the relation $|X| = |Y|$ is definable in $(\mathbb N, <, R)$, by the formula $\forall Z\, \bigl(Z \cap (X \cup Y) = \emptyset \to (R(X \cup Z) \leftrightarrow R(Y \cup Z))\bigr)$.

## Depends on

- [Cardinality relations on finite sets of naturals](cardinality-relations-on-finite-sets.md)

## Proof depends on

- [Ultimately periodic sets of natural numbers](../../../../NumberTheory/digits-numeration/numeration-automatic/cobham-s-theorems-on-recognizable-sets/is-ultimately-periodic-set.md)
- [When the size of a union equals the sum of the sizes](../../../../SetTheory/finite-sets/cardinality-of-finite-sets/when-union-size-is-additive.md)
- [An infinite set has finite subsets of every size](../../../../SetTheory/finite-sets/finiteness-of-subsets-and-ranges/finite-subsets-of-every-size-in-an-infinite-set.md)

## Expansion

- Prove that a unary cardinality relation $R$ is definable in $(\mathbb N, <)$ if $\mathcal I(R)$ is [ultimately periodic](../../../../NumberTheory/digits-numeration/numeration-automatic/cobham-s-theorems-on-recognizable-sets/is-ultimately-periodic-set.md) (Bès, 2013, arXiv:1310.8182v2, Theorem 2.5, proof that (2) implies (1)).
- Prove that if $x < y$ and $z + x \in \mathcal I(R) \leftrightarrow z + y \in \mathcal I(R)$ for all $z \in \mathbb N$, then $\mathcal I(R)$ is ultimately periodic with period $y - x$ (stated without proof in Bès, 2013, arXiv:1310.8182v2, proof of Proposition 3.2).
- Prove that the formula $\forall Z\, \bigl(Z \cap (X \cup Y) = \emptyset \to (R(X \cup Z) \leftrightarrow R(Y \cup Z))\bigr)$ holds exactly when $z + |X| \in \mathcal I(R) \leftrightarrow z + |Y| \in \mathcal I(R)$ for all $z \in \mathbb N$ (stated without proof in Bès, 2013, arXiv:1310.8182v2, proof of Proposition 3.2).

## Sources

- Alexis Bès, "Expansions of MSO by cardinality relations", *Logical Methods in Computer Science* 9(4):18, 2013, doi:10.2168/LMCS-9(4:18)2013; read as arXiv:1310.8182v2, <https://arxiv.org/abs/1310.8182v2>: Theorem 2.5, Proposition 3.2 and its proof.

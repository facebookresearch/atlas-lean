# A non-definable cardinality relation defines a non-definable unary one

Let $\mathcal F$ be the set of finite subsets of $\mathbb N$. Weak monadic second-order (WMSO) formulas over $(\mathbb N, <)$ and its expansions have first-order variables ranging over $\mathbb N$ and set variables ranging over $\mathcal F$; a relation $R \subseteq \mathbb N^m \times \mathcal F^n$ is *definable* in a structure if some WMSO formula defines it there. Let $n \ge 1$ and let $R \subseteq \mathcal F^n$ be a [cardinality relation](cardinality-relations-on-finite-sets.md) that is not definable in $(\mathbb N, <)$. Then some unary cardinality relation $R' \subseteq \mathcal F$ is definable in $(\mathbb N, <, R)$ and not definable in $(\mathbb N, <)$.

## Depends on

- [Cardinality relations on finite sets of naturals](cardinality-relations-on-finite-sets.md)

## Proof depends on

None.

## Expansion

- Define the sections of a relation $R \subseteq \mathcal F^n$ (Bès, Section 1).
- Define the set $\mathcal I(R) = \{(|X_1|, \dots, |X_n|) : (X_1, \dots, X_n) \in R\}$ of a cardinality relation $R$ (Bès, Section 2).
- Define strongly ultimately periodic subsets of $\mathbb N^n$ (Bès, Definition 2.2).
- Prove that a cardinality relation $R$ is definable in $(\mathbb N, <)$ if and only if every section of $\mathcal I(R)$ gives a cardinality relation definable in $(\mathbb N, <)$ and $\mathcal I(R)$ is strongly ultimately periodic (Bès, Theorem 2.5).
- Prove that if some section $R_{i, C}$ of $R$ is not definable in $(\mathbb N, <)$, then the $(n - 1)$-ary cardinality relation $\exists X_i\,(|X_i| = C \wedge R(X_1, \dots, X_n))$ is definable in $(\mathbb N, <, R)$ and not in $(\mathbb N, <)$ (Bès, proof of Theorem 3.4).
- Prove that if $\mathcal I(R)$ is not strongly ultimately periodic, then $|X| = |Y|$ holds exactly when $\forall Z_1 \dots \forall Z_n \bigwedge_{i=1}^{n} \bigl(Z_i \cap (X \cup Y) = \emptyset \to (R(Z_1, \dots, Z_i \cup X, \dots, Z_n) \leftrightarrow R(Z_1, \dots, Z_i \cup Y, \dots, Z_n))\bigr)$, so the relation $|X| = |Y|$ is definable in $(\mathbb N, <, R)$ (Bès, proof of Theorem 3.4).
- Prove that the unary relation "$|X|$ is a square" is a cardinality relation definable in $(\mathbb N, <, \mathrm{EqCard})$, where $\mathrm{EqCard}(X, Y)$ is $|X| = |Y|$, and not definable in $(\mathbb N, <)$ (Bès, proof of Proposition 3.3).

## Sources

- Alexis Bès, "Expansions of MSO by cardinality relations", *Logical Methods in Computer Science* 9(4):18, 2013, doi:10.2168/LMCS-9(4:18)2013; read as arXiv:1310.8182v2, <https://arxiv.org/abs/1310.8182v2>: Sections 1 and 2, Theorem 2.5, Proposition 3.3 and Theorem 3.4 with their proofs.

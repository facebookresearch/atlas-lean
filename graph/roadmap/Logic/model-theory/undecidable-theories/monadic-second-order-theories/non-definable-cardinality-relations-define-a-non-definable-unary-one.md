# A non-definable cardinality relation defines a non-definable unary one

Let $\mathcal F$ be the set of finite subsets of $\mathbb N$. Weak monadic second-order (WMSO) formulas over $(\mathbb N, <)$ and its expansions have first-order variables ranging over $\mathbb N$ and set variables ranging over $\mathcal F$; a relation $R \subseteq \mathbb N^m \times \mathcal F^n$ is *definable* in a structure if some WMSO formula defines it there. Let $n \ge 1$ and let $R \subseteq \mathcal F^n$ be a [cardinality relation](cardinality-relations-on-finite-sets.md) that is not definable in $(\mathbb N, <)$. Then some unary cardinality relation $R' \subseteq \mathcal F$ is definable in $(\mathbb N, <, R)$ and not definable in $(\mathbb N, <)$.

## Depends on

- [Cardinality relations on finite sets of naturals](cardinality-relations-on-finite-sets.md)

## Proof depends on

- [Equicardinality defines addition and multiplication in WMSO of the naturals](equicardinality-defines-addition-and-multiplication-in-wmso-of-the-naturals.md)

## Expansion

- Define, for a relation $R \subseteq S^n$ on a set $S$, an index $i \in [1, n]$ and an element $C \in S$, the section $R_{i, C} = \{(x_1, \dots, x_{i-1}, x_{i+1}, \dots, x_n) : (x_1, \dots, x_{i-1}, C, x_{i+1}, \dots, x_n) \in R\}$ of $R$ (Bès, 2013, arXiv:1310.8182v2, Section 1).
- Define $S \subseteq \mathbb N^n$ to be strongly ultimately periodic if there are $m \in \mathbb N$ and $p_1, \dots, p_n \ge 1$ such that for every $(x_1, \dots, x_n) \in \mathbb N^n$ with $x_i \ge m$ for all $i$, and every $j \in [1, n]$, $(x_1, \dots, x_n) \in S$ if and only if $(x_1, \dots, x_{j-1}, x_j + p_j, x_{j+1}, \dots, x_n) \in S$ (Bès, 2013, arXiv:1310.8182v2, Definition 2.2).
- Prove that for $n = 1$ one may take $R' = R$ (stated without proof in Bès, 2013, arXiv:1310.8182v2, proof of Theorem 3.4).
- Prove that for $n \ge 2$ a cardinality relation $R \subseteq \mathcal F^n$ is definable in $(\mathbb N, <)$ if every section of $\mathcal I(R)$ gives a cardinality relation definable in $(\mathbb N, <)$ and $\mathcal I(R)$ is strongly ultimately periodic (Bès, 2013, arXiv:1310.8182v2, Theorem 2.5, proof that (3) implies (1)).
- Prove that if $n \ge 2$ and some section $R_{i, C}$ of $R$ is not definable in $(\mathbb N, <)$, then the $(n - 1)$-ary cardinality relation $\exists X_i\,(|X_i| = |C| \wedge R(X_1, \dots, X_n))$ is definable in $(\mathbb N, <, R)$ and not in $(\mathbb N, <)$, so that the statement for $n - 1$, applied to it, gives $R'$ (stated without proof in Bès, 2013, arXiv:1310.8182v2, proof of Theorem 3.4).
- Prove that if $\mathcal I(R)$ is not strongly ultimately periodic, then $|X| = |Y|$ holds exactly when $\forall Z_1 \dots \forall Z_n \bigwedge_{i=1}^{n} \bigl(Z_i \cap (X \cup Y) = \emptyset \to (R(Z_1, \dots, Z_i \cup X, \dots, Z_n) \leftrightarrow R(Z_1, \dots, Z_i \cup Y, \dots, Z_n))\bigr)$ (stated without proof in Bès, 2013, arXiv:1310.8182v2, proof of Theorem 3.4).
- Prove that the unary relation "$|X|$ is a square" is a cardinality relation definable in $(\mathbb N, <, \mathrm{EqCard})$, where $\mathrm{EqCard}(X, Y)$ is $|X| = |Y|$, and not definable in $(\mathbb N, <)$ (Bès, 2013, arXiv:1310.8182v2, proof of Proposition 3.3).

## Sources

- Alexis Bès, "Expansions of MSO by cardinality relations", *Logical Methods in Computer Science* 9(4):18, 2013, doi:10.2168/LMCS-9(4:18)2013; read as arXiv:1310.8182v2, <https://arxiv.org/abs/1310.8182v2>: Sections 1 and 2, Theorem 2.5, Proposition 3.3 and Theorem 3.4 with their proofs.

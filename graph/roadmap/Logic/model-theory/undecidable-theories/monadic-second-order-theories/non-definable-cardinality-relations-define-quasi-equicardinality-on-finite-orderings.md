# Non-definable cardinality relations define quasi-equicardinality on finite orderings

Let $n \ge 1$ and let $R \subseteq \mathcal F^n$ be a [cardinality relation](cardinality-relations-on-finite-sets.md) that is not definable in $(\mathbb N, <)$. For $q \ge 1$ let $\mathcal M_q = ([0, q), <, R)$, with $<$ and $R$ restricted to $[0, q)$, and let $I_q(\varphi)$ be the set of pairs $(|X|, |Y|)$ of cardinalities of subsets $X, Y \subseteq [0, q)$ satisfying $\varphi(X, Y)$ in $\mathcal M_q$. Then some monadic second-order formula $\varphi(X, Y)$ over $\{<, R\}$ defines a quasi-equicardinality relation: in every $\mathcal M_q$ whether $\varphi(X, Y)$ holds depends only on $|X|$ and $|Y|$, every pair in $I_q(\varphi)$ has equal entries, and for every $k \ge 1$ there is $Q$ such that for all $q \ge Q$ the set $I_q(\varphi)$ contains $(m, m)$ for every $m < k$.

## Depends on

- [Cardinality relations on finite sets of naturals](cardinality-relations-on-finite-sets.md)

## Proof depends on

None.

## Expansion

- Define the sections $R_{i,C}$ of an $n$-ary relation $R$, the $(n-1)$-ary relations obtained by fixing the $i$-th component to $C$ (Bès, Section 1).
- Define cardinality-definability: a set $S \subseteq \mathbb N^n$ is cardinality-definable in a structure when the cardinality relation $R$ with $\mathcal I(R) = S$ is definable there (Bès, Section 2).
- Define strongly ultimately periodic subsets of $\mathbb N^n$ (Bès, Definition 2.2).
- Prove that if a cardinality relation $R$ is not definable in $(\mathbb N, <)$, then either some section of $\mathcal I(R)$ is not cardinality-definable in $(\mathbb N, <)$ or $\mathcal I(R)$ is not strongly ultimately periodic (Bès, Theorem 2.5).
- Prove that if a unary cardinality relation $R$ is not definable in $(\mathbb N, <)$, then $\mathcal I(R)$ is not strongly ultimately periodic (stated without proof in Bès, proof of Proposition 4.6).
- Prove that for every section $S$ of $\mathcal I(R)$ there are a $\{<, R\}$-formula and a bound $C$ such that in every $\mathcal M_q$ with $q \ge C$ the formula defines the cardinality relation, restricted to $[0, q)$, whose set of cardinality tuples is $S$ (not covered in Bès, proof of Proposition 4.6).

## Sources

- A. Bès, "Expansions of MSO by cardinality relations", *Logical Methods in Computer Science* 9(4):18, 2013, doi:10.2168/LMCS-9(4:18)2013; read as arXiv:1310.8182v2, <https://arxiv.org/abs/1310.8182v2>: Sections 1 and 2, Definitions 2.2 and 4.5, Theorem 2.5 and Proposition 4.6 with its proof.

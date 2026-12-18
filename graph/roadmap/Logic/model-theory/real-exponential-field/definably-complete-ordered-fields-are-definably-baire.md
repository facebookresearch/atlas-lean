# Definably complete expansions of ordered fields are definably Baire

Let $\mathbb{K}$ be a definably complete first-order expansion of an ordered field $(K, <, +, \cdot)$. Then $\mathbb{K}$ is definably Baire: there is no parametrically $\mathbb{K}$-definable subset $Y \subseteq K^{>0} \times K$ such that:

1. for every $t \in K^{>0}$, the fibre $Y_t = \{a \in K \mid (t, a) \in Y\}$ is nowhere dense in $K$ with respect to the order topology;
2. $Y_s \subseteq Y_t$ for all $s, t \in K^{>0}$ with $s < t$; and
3. $\bigcup_{t \in K^{>0}} Y_t = K$.

## Depends on

- [O-minimal, definably complete, definably Baire structures and Pfaffian chains](o-minimal-definably-complete-and-baire-structures.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. Hieronymi (`arXiv:1101.1194v5`, §1, p. 1) notes that Theorem A resolves a conjecture of Fornasiero and Servi, removing the definably Baire assumption from definable analogues of the Kuratowski–Ulam theorem, a restricted Sard theorem, and o-minimality results for Pfaffian functions in definably complete expansions of ordered fields. The proof reduces to the case where $\mathbb{K}$ defines an unbounded closed discrete subset $D \subseteq K_{\ge 0}$ and a definable function $f : D \to K$ with dense image, citing Fornasiero (`[2, Corollary 6.6]` (not read; unverified)), together with the nested intersection property of definable decreasing families of closed bounded sets from Miller (2001, Lemma 1.9 (not read; unverified)).

## Sources

- P. Hieronymi, "An analogue of the Baire Category Theorem", *Journal of Symbolic Logic* 78(1) (2013), 207–213, doi:10.2178/jsl.7801140 (not read; unverified), read in arXiv:1101.1194v5 (23 May 2012, <https://arxiv.org/abs/1101.1194v5>), whose numbering and page numbers are used: §1, Theorem A, p. 1; §2–3, Facts 1–3 and proof of Theorem A, pp. 2–6.
- L. S. Krapp, *Algebraic and Model Theoretic Properties of O-minimal Exponential Fields*, Doctoral Thesis, Universität Konstanz, 2019 (<https://kops.uni-konstanz.de/handle/123456789/47905>): §4.1.3, Theorem 4.22, p. 60.

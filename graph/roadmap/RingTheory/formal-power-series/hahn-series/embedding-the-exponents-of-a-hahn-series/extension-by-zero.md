# Extending a Hahn series by zero along an order embedding

Let $G$ and $D$ be partially ordered sets and $i:G\hookrightarrow D$ an order embedding: $i$ is injective and $i(a)\le i(b)$ exactly when $a\le b$. Let $R$ be a set with a distinguished zero. A Hahn series $x$ on $G$ has a coefficient $x_a\in R$ at each $a\in G$. Its nonzero support is partially well-ordered: every infinite sequence of support indices has a pair in nondecreasing order, with the earlier index first.

The **extension by zero** $i_*x$ is the Hahn series on $D$ with coefficient $x_a$ at $i(a)$ for each $a\in G$, and coefficient zero at every $d\notin i(G)$. The exponent changes; the coefficient does not. No addition on the exponents or coefficients is needed.

## Sources

- Salma Kuhlmann and Michele Serra, [*The automorphism group of a valued field of generalised formal power series*](https://arxiv.org/pdf/2107.03362v1), arXiv:2107.03362v1, Definition 3.5.2, equation (3.20), p. 15, for the special case of reindexing a Hahn field by an order automorphism of its exponent group, taking the coefficient automorphism to be the identity. The formula there does not treat embeddings with a proper image.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [HahnSeries.embDomain](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/HahnSeries/Basic.lean#L436 "HahnSeries.embDomain").

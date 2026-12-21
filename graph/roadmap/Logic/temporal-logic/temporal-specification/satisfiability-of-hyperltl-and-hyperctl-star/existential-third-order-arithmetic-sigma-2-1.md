# The class Σ²₁ of existential third-order arithmetic

In arithmetic over $\mathbb N$ with signature $(0,1,+,\cdot,<)$, a type $0$ object is a natural number, a type $1$ object is a function $\mathbb N\to\mathbb N$, and a type $2$ object is a function $(\mathbb N\to\mathbb N)\to\mathbb N$.

The class $\Sigma^2_1$ consists of the sets of natural numbers of the form

$$
\{x\in\mathbb N\mid \exists F_0\cdots\exists F_k\;\psi(x,F_0,\ldots,F_k)\},
$$

where $k\in\mathbb N$, each $F_i$ has type $2$, and $\psi$ is an arithmetic formula whose free variables are among $x,F_0,\ldots,F_k$ and which permits arbitrary existential and universal quantification over objects of types $0$ and $1$. Natural numbers include $0$.

## Depends on

None.

## Proof depends on

None.

## Sources

- M. Fortin, L. B. Kuijer, P. Totzke and M. Zimmermann, "HyperLTL Satisfiability Is Highly Undecidable, HyperCTL* is Even Harder", *Logical Methods in Computer Science* 21(1), 2025, article 3, <https://doi.org/10.46298/lmcs-21(1:3)2025>; arXiv:2303.16699v5, <https://arxiv.org/abs/2303.16699v5>, Section 2.3.

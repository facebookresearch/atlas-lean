# Diophantine sets in an interpreted language

Let $L$ be a language interpreted on a set $R$, with a constant $0$ and equality. An $L$-term is built from variables and constants by applying the function symbols of $L$. A basic (atomic) formula applies a relation symbol to terms of its arity; an equality of two terms is one such formula.

A subset $S\subseteq R^k$ is **Diophantine in $(R,L)$** if there are finitely many basic formulas $f_1,\ldots,f_r$ in free variables $\mathbf x=(x_1,\ldots,x_k)$ and auxiliary variables $\mathbf y=(y_1,\ldots,y_\ell)$ such that

$$
S=\left\{\mathbf x\in R^k:\exists\,\mathbf y\in R^\ell,\quad f_1(\mathbf x,\mathbf y)\land\cdots\land f_r(\mathbf x,\mathbf y)\right\}.
$$

The formulas are evaluated in the given interpretation. For example, in a ring language with equality as its only relation, the conjunction is a [finite system of ring equations](systems-of-ring-equations.md), with the auxiliary variables existentially quantified.

## Depends on

- [Terms of a first-order language](../../../../Algebra/algebraic-identities/undecidable-properties-of-finite-algebras/terms-of-a-first-order-language.md)
- [Evaluation of terms in a structure](../../../../Algebra/algebraic-identities/undecidable-properties-of-finite-algebras/evaluation-of-first-order-terms.md)

## Proof depends on

None.

## Sources

- A. Eggink, [“Hilbert’s tenth problem for some noncommutative rings”](https://doi.org/10.1016/j.apal.2026.103745), *Annals of Pure and Applied Logic* 177 (2026), article 103745. Version read and numbered here: [arXiv:2410.03485v1](https://arxiv.org/abs/2410.03485v1), §3 (language conventions) and Definition 5.0.1 (terms, basic formulas, and Diophantine sets).

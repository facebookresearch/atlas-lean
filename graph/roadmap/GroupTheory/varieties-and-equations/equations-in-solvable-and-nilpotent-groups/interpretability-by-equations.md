# Interpretability by equations

Let $\mathcal M$ be an algebraic structure whose language $L_{\mathcal M}$ has function, relation and constant symbols. An *equation* over $\mathcal M$ is an atomic formula $t_1 = t_2$, where $t_1, t_2$ are [terms](../../../Algebra/algebraic-identities/undecidable-properties-of-finite-algebras/terms-of-a-first-order-language.md) of $L_{\mathcal M}$ built from variables and from constants naming elements of $\mathcal M$; so equations may use any elements of $\mathcal M$ as coefficients.

**Definition.**

1. A subset $D \subseteq \mathcal M^k$ is *e-definable* (*definable by equations*) in $\mathcal M$ if there are a finite system $\Sigma(x_1, \ldots, x_k, y_1, \ldots, y_l)$ of equations over $\mathcal M$ and $l \ge 0$ such that $D$ is the set of tuples $(c_1, \ldots, c_k) \in \mathcal M^k$ for which $\Sigma(c_1, \ldots, c_k, y_1, \ldots, y_l)$ has a solution $y_1, \ldots, y_l$ in $\mathcal M$. If $e_1, \ldots, e_m$ are the equations of $\Sigma$, the formula $\exists y_1 \cdots \exists y_l\, (e_1 \wedge \cdots \wedge e_m)$ is a *Diophantine formula*.
2. An algebraic structure $\mathcal A$ with language $L_{\mathcal A}$ is *e-interpretable* (*interpretable by equations*) in $\mathcal M$ if, for some $k \ge 1$, there are a set $D \subseteq \mathcal M^k$ and a surjective map $\phi\colon D \to \mathcal A$, the *coordinate map*, such that each of the following subsets of powers of $\mathcal M^k$ is e-definable in $\mathcal M$: the set $D$; the set of pairs $(d, d') \in D^2$ with $\phi(d) = \phi(d')$; for each function symbol $f$ of arity $r$, the set of tuples $(d_1, \ldots, d_r, d) \in D^{r+1}$ with $f^{\mathcal A}(\phi(d_1), \ldots, \phi(d_r)) = \phi(d)$; for each relation symbol $R$ of arity $r$, the set of tuples $(d_1, \ldots, d_r) \in D^r$ with $(\phi(d_1), \ldots, \phi(d_r)) \in R^{\mathcal A}$; and for each constant symbol $c$, the set $\phi^{-1}(c^{\mathcal A})$. Here a subset of $(\mathcal M^k)^r$ is read as a subset of $\mathcal M^{kr}$.

For a group, the language is [the first-order language of groups](../../../Logic/model-theory/first-order-language-of-groups/group-language.md), and the equations over a group $G$ are, up to rearranging, the equations $w = 1$ with $w$ a word in the variables and elements of $G$.

## Depends on

- [Solution set of a system of equations](../equationally-noetherian-groups/solutions-2.md)
- [Interpreting a first-order language](../../../Logic/model-theory/first-order-structures-and-their-theories/first-order-structures/interpreting-a-first-order-language.md)
- [Terms of a first-order language](../../../Algebra/algebraic-identities/undecidable-properties-of-finite-algebras/terms-of-a-first-order-language.md)
- [Evaluation of terms in a structure](../../../Algebra/algebraic-identities/undecidable-properties-of-finite-algebras/evaluation-of-first-order-terms.md)
- [The first-order language of groups](../../../Logic/model-theory/first-order-language-of-groups/group-language.md)

## Proof depends on

None.

## Sources

- O. Kharlampovich and A. Miasnikov, "The Diophantine problem in iterated wreath products of free abelian groups is undecidable", *International Journal of Algebra and Computation*, Online Ready (published online 14 May 2026), pp. 1–14, doi:10.1142/S0218196726400096 (not read; unverified); read in arXiv:2502.09442v1, <https://arxiv.org/abs/2502.09442v1>: §3.1, Definitions 1 and 2, p. 6, where the notion is credited to Garreta, Miasnikov and Ovchinnikov.

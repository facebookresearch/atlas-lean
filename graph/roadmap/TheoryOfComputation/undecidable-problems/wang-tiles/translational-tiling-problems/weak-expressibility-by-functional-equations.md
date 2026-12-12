# Weak expressibility by functional equations with subsets

Let $G$ be a finitely generated abelian group and $H$ a finite abelian group, both written additively. A property $P$ of functions $\alpha:G\to H$ is **expressible** if a finite system of equations characterizes exactly the functions obeying $P$. Each equation has shifts $h_{ij}\in G$, sets $E_{ij}\subseteq H$, and a right-hand side $E'_i\subseteq H$. Its required equality is

$$
\biguplus_{j=1}^{J_i}\bigl(\alpha(x+h_{ij})+E_{ij}\bigr)=E'_i
\qquad (x\in G,\ 1\le i\le M).
$$

The union must be disjoint, and the right-hand side need not be all of $H$. For a finite tuple of functions $\alpha_u:G\to H_u$ with finite abelian targets, use the same definition with target $\prod_u H_u$.

A property of such a tuple is **weakly expressible** if there is an expressible property of an extended tuple such that the original tuple satisfies the given property precisely when some choice of the auxiliary functions satisfies the extended property. The additional targets are again a finite collection of finite abelian groups. A property is *satisfiable* when at least one tuple satisfies it.

## Depends on

- [Abelian group](../../../../GroupTheory/group-basics/abelian-group.md)
- [Finitely generated group](../../../../GroupTheory/presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/finitely-generated-group.md)

## Proof depends on

None.

## Sources

- Rachel Greenfeld and Terence Tao, [*Undecidability of translational monotilings*](https://doi.org/10.4171/JEMS/1673), *Journal of the European Mathematical Society*, published online 2025. [arXiv:2309.09504v2](https://arxiv.org/abs/2309.09504v2), Definition 6.1(i)–(iv) and Remark 6.2.

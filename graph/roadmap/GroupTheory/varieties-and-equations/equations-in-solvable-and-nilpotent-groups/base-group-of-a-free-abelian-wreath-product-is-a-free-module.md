# The base group of a wreath product of free abelian groups is a free module over the group ring

The base group of the wreath product of two free abelian groups of finite rank is a free module over the integral group ring of the active group, with the given basis of the other factor as a module basis.

Fix free abelian groups $A$ and $B$, of ranks $m \ge 1$ and $n \ge 1$, written multiplicatively, with bases $a_1, \ldots, a_m$ and $b_1, \ldots, b_n$. Let $G = B \wr A$ be their [restricted wreath product](../../soluble-finite-groups/solubility-nilpotency-and-subnormality/restricted-wreath.md), with base group $N$, the finitely supported functions from $A$ to $B$; identify $B$ with the functions supported at the identity of $A$, and $A$ with its copy in $G$. Let $\mathbb Z A$ be the integral group ring of $A$, whose elements are the finite integer combinations $\sum_i k_i x_i$ of elements $x_i \in A$. The group $N$ is [abelian](../../group-basics/abelian-group.md), and conjugation by elements of $A$ makes it a $\mathbb Z A$-module, written exponentially: for $u \in N$ and $r = \sum_i k_i x_i \in \mathbb Z A$,

$$
u^r = \prod_i x_i^{-1} u^{k_i} x_i .
$$

**Lemma.** The $\mathbb Z A$-module $N$ is free with basis $b_1, \ldots, b_n$: every $u \in N$ can be written as $u = b_1^{r_1} \cdots b_n^{r_n}$ with $r_1, \ldots, r_n \in \mathbb Z A$, and $r_1, \ldots, r_n$ are determined by $u$.

## Depends on

- [Restricted wreath product](../../soluble-finite-groups/solubility-nilpotency-and-subnormality/restricted-wreath.md)
- [Abelian group](../../group-basics/abelian-group.md)

## Proof depends on

Dependencies not recorded.

## Expansion

This node is still to be broken down. Its proof is not in the source read here, which lists the statement among the known properties of these wreath products without proof (§2.2, property 4, p. 4).

## Sources

- O. Kharlampovich and A. Miasnikov, "The Diophantine problem in iterated wreath products of free abelian groups is undecidable", *International Journal of Algebra and Computation*, Online Ready (published online 14 May 2026), pp. 1–14, doi:10.1142/S0218196726400096 (not read; unverified); read in arXiv:2502.09442v1, <https://arxiv.org/abs/2502.09442v1>: §2.1, property 2 and the conjugation notation (p. 3), and §2.2, property 4 (p. 4).

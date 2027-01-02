# Solving systems of equations is undecidable in Z wr Z

No algorithm decides whether a finite system of equations with constants has a solution in the wreath product $\mathbb{Z} \wr \mathbb{Z}$, answering a problem of Kharlampovich, López and Miasnikov.

An equation with constants over a group $G$ is $w(x_1, \dots, x_k) = 1$ with $w$ a word in variables $x_i$ and elements of $G$; a solution assigns elements of $G$ to the variables. Solving systems of equations is undecidable in $\mathbb{Z} \wr \mathbb{Z}$ (Theorem 1.3 of the source), answering a problem of Kharlampovich, López and Miasnikov; a fortiori the existential theory of $\mathbb{Z} \wr \mathbb{Z}$ with constants is undecidable. The result was proved first by Myasnikov and Romanovskii (2012), for the iterated wreath products of $k \ge 2$ infinite cyclic groups, stated as the undecidability of their universal theories with constants, with a proof about the Diophantine problem (as recalled in the introduction of arXiv:2502.09442v1); Dong's proof is different.

The same method gives a finitely generated abelian-by-cyclic group $\mathcal{A} \rtimes \mathbb{Z}$ and elements $h_1, \dots, h_m$ such that it is undecidable, given $h_0$, whether there are $g_0, \dots, g_m$ with $(g_0 h_0 g_0^{-1})(g_1 h_1 g_1^{-1}) \cdots (g_m h_m g_m^{-1}) = 1$ (Theorem 1.4); so solving a single quadratic (spherical) equation is undecidable in this group, answering a problem of Lysenok and Ushakov.

By contrast, systems of quadratic equations are decidable in $A \wr \mathbb{Z}$ for every finitely generated abelian group $A$, and in $\mathrm{BS}(1, p)$ (results recalled in the source).

## Depends on

- [Group](../../group-basics/group.md)
- [Restricted wreath product](../../soluble-finite-groups/solubility-nilpotency-and-subnormality/restricted-wreath.md)
- [Abelian group](../../group-basics/abelian-group.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Solution set of a system of equations](../equationally-noetherian-groups/solutions-2.md)
- [The first-order language of groups](../../../Logic/model-theory/first-order-language-of-groups/group-language.md)
- [Complete theory of a first-order structure](../../../Logic/first-order-logic/theory-of-structure.md)

## Proof depends on


- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)
- [A fixed system of Laurent divisibility constraints is undecidable](laurent-divisibility-undecidable.md)
- [Quotient module](../../../Algebra/modules/quotient-module.md), for equality of classes in the module of Theorem 1.1.
- [Divisibility in a product of semigroups](../../../Algebra/divisibility-and-gcd/divisibility-in-a-product-of-semigroups.md), for the coordinate divisibility conditions in Theorem 1.1.

## Expansion

The fixed divisibility system of Proposition 3.1 supplies the undecidable input for both routes. The module step in Theorem 1.1 takes $R=\mathbb{Z}[X,X^{-1}]$ and the quotient of $R^k$ by the submodule $p_1R\times\cdots\times p_kR$. In that quotient the divisibility conditions must be shown equivalent to $\sum_{i=1}^{n}X^{z_i}f_i=f_0$, where the $f_i$ for $1\le i\le n$ are the fixed coefficient classes and $f_0$ is the input class.

Theorem 1.3 uses Proposition 3.1 directly. Its reduction uses the identification of the base of the restricted wreath product with the additive Laurent polynomial ring and the formula that conjugation by the $b$th power of the active generator acts as multiplication by $X^b$. The zero-divisor rows become exact equalities of base elements; the rows with divisors $(X-1)^2$ and $(X-1)^3$ use the two- and three-fold nested commutator conditions of Lemma 4.1, with separate auxiliary variables in each row. The equivalence of the resulting group system with the original system uses the same differences $z_i=b_i-b_0$ in every row, where $b_i$ is the cyclic coordinate of the $i$th conjugator.

Theorem 1.4 uses the module from Theorem 1.1 to form a finitely generated semidirect product $\mathcal A\rtimes\mathbb{Z}$, with $1\in\mathbb{Z}$ acting by multiplication by $X$. Its reduction uses $(a,b)(f,0)(a,b)^{-1}=(X^bf,0)$ to show that a product of conjugates of $(-f_0,0),(f_1,0),\ldots,(f_n,0)$ equals the identity for some conjugators if and only if the original module equation is solvable, again taking exponents relative to the conjugator of $(-f_0,0)$.

## Sources

- R. Dong, "Linear equations with monomial constraints and decision problems in abelian-by-cyclic groups", in Proceedings of the 2025 Annual ACM-SIAM Symposium on Discrete Algorithms (SODA 2025), SIAM (2025), 1892–1908, https://doi.org/10.1137/1.9781611978322.59; read in arXiv:2406.08480v3, whose numbering is used here (Theorems 1.1, 1.3 and 1.4 of arXiv:2406.08480v3).
- Olga Kharlampovich and Alexei Miasnikov, "The Diophantine problem in iterated wreath products of free abelian groups is undecidable", *International Journal of Algebra and Computation*, 2026, pp. 1–14, doi:10.1142/S0218196726400096; read as arXiv:2502.09442v1, <https://arxiv.org/abs/2502.09442v1>: the introduction, for the earlier proof by Myasnikov and Romanovskii.
- A. G. Myasnikov and N. S. Romanovskii, "Universal theories for rigid soluble groups", *Algebra and Logic* 50 (2012), 539–552, doi:10.1007/s10469-012-9164-y: the earlier proof, as recalled in the introduction of the Kharlampovich–Miasnikov paper above; not read.

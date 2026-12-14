# Elements cutting the dimension of the support of a Cohen–Macaulay module form a regular sequence

Let $R$ be a [Noetherian ring](../../noetherian-and-artinian-rings/noetherian-ring.md) that is a [local ring](../local-rings-and-residue-fields/local-ring.md) with maximal ideal $\mathfrak m$. Let $M$ be a [Cohen–Macaulay module](cohen-macaulay-module.md) over $R$ whose [support](../../modules/module-support.md) has [Krull dimension](../krull-dimension/krull-dimension.md) $d$. Let $c \ge 0$ be an integer and let $g_1, \ldots, g_c \in \mathfrak m$ be elements such that the [quotient module](../../../Algebra/modules/quotient-module.md) $M/(g_1, \ldots, g_c)M$ satisfies

$$
\dim \operatorname{Supp}(M/(g_1, \ldots, g_c)M) = d - c.
$$

Then $g_1, \ldots, g_c$ is an $M$-[regular sequence](../regular-sequence.md), and can be extended to a maximal $M$-regular sequence.

## Expansion

A good expansion of this node links, under Proof depends on, the results its proof uses that have no page of their own: that in the chain of support intersections each step decreases the dimension at most by $1$; the successive regularity step for the modules $M/(g_1, \ldots, g_i)$ and the elements $g_{i+1}$; the choice of $g_{c+1} \in \mathfrak m$ outside the finitely many minimal primes when $c < d$ (proof of Proposition 10.103.4, The Stacks Project, Section 10.103 (Cohen-Macaulay modules)).

## Depends on

- [Cohen–Macaulay module over a Noetherian local ring](cohen-macaulay-module.md)
- [Krull dimension of a commutative semiring](../krull-dimension/krull-dimension.md)
- [Local ring](../local-rings-and-residue-fields/local-ring.md)
- [Noetherian ring](../../noetherian-and-artinian-rings/noetherian-ring.md)
- [Quotient module](../../../Algebra/modules/quotient-module.md)
- [Regular sequence on a module](../regular-sequence.md)
- [Support of a module](../../modules/module-support.md)

## Proof depends on

- The Stacks Project, Section 10.103 (Cohen-Macaulay modules): in the chain of successive support intersections each step decreases the dimension at most by $1$.
- The Stacks Project, Section 10.103 (Cohen-Macaulay modules): the step applied successively to the modules $M/(g_1, \ldots, g_i)$ and the elements $g_{i+1}$ to conclude regularity.
- The Stacks Project, Section 10.103 (Cohen-Macaulay modules): the step choosing $g_{c+1} \in \mathfrak m$ outside the finitely many minimal primes of the support intersection when $c < d$.

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 10.103 (Cohen-Macaulay modules), Proposition 10.103.4.

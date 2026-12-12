# The forest algebra $U_1$

In the two-element forest algebra $U_1$ a forest records only whether it has reached the absorbing value $\infty$, and the vertical monoid has only the identity and the element that forces that value.

$U_1$ is the [forest algebra](forest-algebra.md) whose horizontal monoid is $\{0, \infty\}$, written additively with identity $0$ and with $\infty$ absorbing, so that

$$0 + 0 = 0, \qquad 0 + \infty = \infty + 0 = \infty + \infty = \infty,$$

and whose vertical monoid has two elements: the identity $\square$ and an element, written $0$ again, that is absorbing for the composition and sends both horizontal elements to $\infty$, so that $0 \cdot 0 = 0 \cdot \infty = \infty$. The symbol $0$ thus names both the identity of the horizontal monoid and the absorbing element of the vertical monoid, as in the source, which writes $1$ for the identity $\square$ of the vertical monoid. It is the two-element algebra of the example on the [forest algebra](forest-algebra.md) page, where the absorbing element of the horizontal monoid is written $1$ and the vertical monoid is given as the identity map together with the constant map of that value.

The nonidentity transformation squares to itself. Thus neither element of this two-element vertical monoid can generate a nontrivial subgroup, so the monoid is [aperiodic](../../automaton-minimization-and-algebraic-theory/varieties-and-algebraic-characterizations/aperiodic-finite-monoids.md).

## Depends on

- [Forest algebra](forest-algebra.md)

## Proof depends on

None.

## Sources

- M. Bojańczyk, H. Straubing and I. Walukiewicz, "Wreath products of forest algebras, with applications to tree logics", *Logical Methods in Computer Science* 8(3:19), 2012, [doi:10.2168/LMCS-8(3:19)2012](https://doi.org/10.2168/LMCS-8%283%3A19%292012), published journal edition: Section 5, the paragraph after Theorem 5.2 describing the algebras of Figure 2 ($U_1$ is the forest algebra $(\{0, \infty\}, \{1, 0\})$ with $0 \cdot \infty = 0 \cdot 0 = \infty$, the additive absorbing element being written $\infty$ and the multiplicative one $0$, and its vertical monoid being the unique smallest nontrivial aperiodic monoid).

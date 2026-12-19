# Congruence ideals of Boolean algebras with unary operators

Let $S$ be a finite set and let $\mathfrak A = (A,+,\cdot,-,0,1,(f_i)_{i\in S})$ be a [Boolean algebra with unary operators](../../completeness-undecidability/boolean-algebra-with-unary-operators.md). Here $+$ is join, $\cdot$ is meet, $-$ is complement, $0$ and $1$ are the bounds, and each $f_i$ preserves $0$ and binary joins.

Let $I$ be an ideal of the underlying [Boolean algebra](../../../../../Order/lattices-boolean-algebras/boolean-and-heyting-algebras/boolean-algebra.md): $I\subseteq A$ contains $0$, is downward closed in the Boolean order and is closed under binary joins. We call $I$ a *congruence ideal* of $\mathfrak A$ if there is a [congruence](../../../../../Algebra/algebraic-identities/undecidable-properties-of-finite-algebras/congruences-of-an-algebra.md) $\theta$ of $\mathfrak A$ such that

$$
I = \{x\in A : (x,0)\in\theta\}.
$$

Compatibility is required for the Boolean operations and for every $f_i$. If $S$ is empty, only the Boolean operations remain.

## Depends on

- [Boolean algebra with unary modal operators](../../completeness-undecidability/boolean-algebra-with-unary-operators.md)
- [Boolean algebra](../../../../../Order/lattices-boolean-algebras/boolean-and-heyting-algebras/boolean-algebra.md)
- [Congruences of an algebra](../../../../../Algebra/algebraic-identities/undecidable-properties-of-finite-algebras/congruences-of-an-algebra.md)

## Proof depends on

None.

## Sources

- P. Jipsen, “Discriminator varieties of Boolean algebras with residuated operators”, *Banach Center Publications* 28 (1993), 239–252. Locators follow the [author’s copy](https://www1.chapman.edu/~jipsen/reslat/jipsendvr3.pdf): §1, p. 1 (operators), and §2, p. 4 (definition before Lemma 1), restricted here to a finite family of unary operators.
- S. Burris and H. P. Sankappanavar, *A Course in Universal Algebra*, Springer, 1981. Numbering follows the [Millennium Edition, 2012 update](https://www.math.uwaterloo.ca/~snburris/htdocs/UALG/univ-algebra2012.pdf): Chapter IV, §3, Definition 3.1, p. 127 (Boolean ideals).

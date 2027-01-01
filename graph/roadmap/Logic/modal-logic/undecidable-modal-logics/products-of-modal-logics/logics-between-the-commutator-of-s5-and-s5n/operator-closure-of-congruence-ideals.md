# Congruence ideals are the Boolean ideals closed under the given operators

Let $\mathfrak A$ be a [Boolean algebra with unary operators](../../completeness-undecidability/boolean-algebra-with-unary-operators.md) $f_i$ indexed by a finite set $S$. Write $A$ for its carrier, $+$ for join, $\cdot$ for meet, $-$ for complement and $0$ for the least element. Let $I$ be an ideal of its underlying [Boolean algebra](../../../../../Order/lattices-boolean-algebras/boolean-and-heyting-algebras/boolean-algebra.md). Then

$$
I \text{ is a congruence ideal of } \mathfrak A
\quad\Longleftrightarrow\quad
\forall i\in S\;\forall x\in I,\quad f_i(x)\in I.
$$

The closure condition is vacuous if $S$ is empty. For a [congruence ideal](congruence-ideals-of-unary-baos.md) $I$, the unique [congruence](../../../../../Algebra/algebraic-identities/undecidable-properties-of-finite-algebras/congruences-of-an-algebra.md) $\theta$ of $\mathfrak A$ with $I$ as the class of $0$ is given, for $x,y\in A$, by

$$
(x,y)\in\theta \quad\Longleftrightarrow\quad (x\cdot(-y))+((-x)\cdot y)\in I.
$$

## Depends on

- [Boolean algebra with unary modal operators](../../completeness-undecidability/boolean-algebra-with-unary-operators.md)
- [Boolean algebra](../../../../../Order/lattices-boolean-algebras/boolean-and-heyting-algebras/boolean-algebra.md)
- [Congruence ideals of Boolean algebras with unary operators](congruence-ideals-of-unary-baos.md)
- [Congruences of an algebra](../../../../../Algebra/algebraic-identities/undecidable-properties-of-finite-algebras/congruences-of-an-algebra.md)

## Proof depends on

- [The ring of a Boolean algebra](../../../../../Algebra/rings-and-fields/boolean-rings-basics/ring-from-a-boolean-algebra.md)

## Sources

- P. Jipsen, “Discriminator varieties of Boolean algebras with residuated operators”, *Banach Center Publications* 28 (1993), 239–252. Locators follow the [author’s copy](https://www1.chapman.edu/~jipsen/reslat/jipsendvr3.pdf): §1, pp. 1–2 (operator translates and symmetric difference), and §2, p. 4 (the correspondence preceding Lemma 1, Lemma 1 and its proof), here for finitely many unary operators.
- S. Burris and H. P. Sankappanavar, *A Course in Universal Algebra*, Springer, 1981. Numbering follows the [Millennium Edition, 2012 update](https://www.math.uwaterloo.ca/~snburris/htdocs/UALG/univ-algebra2012.pdf): Chapter IV, §3, Definition 3.1, p. 127, and Theorem 3.5, pp. 128–130 (the Boolean congruence determined by the class of $0$).

# Exactness of the Puppe sequence on based homotopy classes

Let $(X,A)$ be a CW pair of [based spaces](based-space.md) with $A$ a subcomplex of $X$ containing the basepoint, where the basepoint is a 0-cell. Let $X/A$ be the quotient collapsing $A$ to a point, and $\Sigma$ the reduced suspension, $\Sigma Y=S^1\wedge Y$ with $\wedge$ the [smash product](smash-product-of-based-spaces.md). Then there is a Puppe sequence

$$
A\hookrightarrow X\to X/A\to\Sigma A\hookrightarrow\Sigma X\to\Sigma(X/A)\to\Sigma^2A\hookrightarrow\Sigma^2X\to\cdots
$$

where $\Sigma X/\Sigma A$ is identified with $\Sigma(X/A)$, and all later maps are suspensions of the first three. For another such pair $(Y,B)$, a map $(X,A)\to(Y,B)$ induces a map between the Puppe sequences of these pairs, with homotopy-commutative squares. Let $K$ be a [based space](based-space.md). For any [based space](based-space.md) $Z$, write $\langle Z,K\rangle$ for basepoint-preserving homotopy classes of maps $Z\to K$. Taking these classes for the spaces above gives

$$
\langle A,K\rangle\leftarrow\langle X,K\rangle\leftarrow\langle X/A,K\rangle\leftarrow\langle\Sigma A,K\rangle\leftarrow\langle\Sigma X,K\rangle\leftarrow\cdots
$$

with maps defined by composition with the maps above. The sets are groups starting with $\langle\Sigma A,K\rangle$, and [abelian groups](../../../GroupTheory/group-basics/abelian-group.md) from $\langle\Sigma^2A,K\rangle$ onward, with homomorphisms between them. This sequence is exact.

## Depends on

- [Based Space](based-space.md)
- [Smash product of based spaces](smash-product-of-based-spaces.md)
- [Abelian group](../../../GroupTheory/group-basics/abelian-group.md)

## Proof depends on

- [For a CW pair $(X, A)$ with $A$ contractible, the quotient map $X \to X/A$ is a homotopy equivalence](../homotopy-theory/cw-collapse-contractible-subcomplex-homotopy-equivalence.md)
- [A CW subcomplex is a cofibration](../homotopy-theory/cw-pair-cofibration.md)
- [Equality of unital operations under interchange](../../../Algebra/algebraic-identities/commutativity-from-the-interchange-law/equality-of-interchanging-operations.md): agreement of the products on $\langle\Sigma^2 A,K\rangle$ defined by concatenation in the two suspension coordinates.
- [Associativity from the interchange law](../../../Algebra/algebraic-identities/commutativity-from-the-interchange-law/associativity-from-interchange.md): associativity of concatenation in the inner suspension coordinate on based homotopy classes.
- [Commutativity from the interchange law](../../../Algebra/algebraic-identities/commutativity-from-the-interchange-law/statement.md): commutativity of the same product on double suspensions.

## Expansion

- The group law on based homotopy classes out of a suspension, including descent of concatenation to classes, the constant class and reversal.
- The interchange law for the two concatenations on a double suspension.
- Preservation of the group law by precomposition with the suspended maps of the Puppe sequence.

## Sources

- Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press (2002), Section 4.3, pp. 397-399, for the Puppe sequence (2), the induced sequence (3) and its exactness.

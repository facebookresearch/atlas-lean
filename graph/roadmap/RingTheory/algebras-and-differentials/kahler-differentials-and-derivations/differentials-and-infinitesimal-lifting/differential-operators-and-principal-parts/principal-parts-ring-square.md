# The map on principal parts from a commutative square of rings

Let $A\to B$ and $A'\to C$ be homomorphisms of commutative rings with identity. Let $u:A\to A'$ and $v:B\to C$ be ring homomorphisms such that the two composites $A\to C$ agree. All maps preserve the identity.

Let $J$ and $K$ be the multiplication kernels in $B\otimes_A B$ and $C\otimes_{A'} C$. The map $b\otimes c\mapsto v(b)\otimes v(c)$ sends $J$ into $K$. For each $n\ge 0$ the induced comparison is a $C$-algebra homomorphism

$$
\begin{aligned}
P^n_{B/A}(B)\otimes_B C&\longrightarrow P^n_{C/A'}(C),\\
[b\otimes c]\otimes z&\longmapsto [zv(b)\otimes v(c)].
\end{aligned}
$$

Brackets denote classes modulo the respective $(n+1)$st powers. Both algebras of principal parts use their first tensor factor for scalars, and $C$ is a $B$-algebra via $v$.

## Depends on

- [Commutative rings with identity](../../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Universal property of the tensor product of modules](../../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/universal-property.md)
- [The diagonal quotient defining principal parts](diagonal-quotient.md)
- [Ideals](../../../../commutative-rings/ideals-and-ideal-operations/ideal.md)
- [Products of ideals](../../../../commutative-rings/ideals-and-ideal-operations/operations-on-ideals/sum-intersection-product-of-ideals.md)
- [Quotient rings](../../../../commutative-rings/ideals-and-ideal-operations/quotient-ring.md)

## Proof depends on

- A pair of algebra maps into a commutative algebra over the same base determines a unique algebra map from their tensor product.
- A ring map descends to a map of quotient rings when it sends the source ideal into the target ideal.

## Sources

- A. Grothendieck, [*Éléments de géométrie algébrique IV, quatrième partie*](https://www.numdam.org/item/PMIHES_1967__32__5_0.pdf), Publications Mathématiques de l’IHÉS 32 (1967), §§16.3.5 and 16.3.7, p. 15, for the first factor and quotient; (16.4.3.1) and (16.4.3.3), pp. 17–18, for the algebra map; §16.4.4, p. 18, for the image of the diagonal ideal and the affine quotient map.
- A. Grothendieck, [*Éléments de géométrie algébrique I. Le langage des schémas*](https://www.numdam.org/item/PMIHES_1960__4__5_0.pdf), Publications Mathématiques de l’IHÉS 4 (1960), Proposition 3.2.2 and Corollary 3.2.3, p. 105, for the tensor product map.

# Automorphisms of a generalized quaternion group of order at least sixteen

Let $n\ge4$ and $R=\mathbb Z/2^{n-1}\mathbb Z$. For the standard generators $x,y$ of $Q_{2^n}$, each automorphism is specified by $x\mapsto x^a$ and $y\mapsto x^b y$ for a unique $(a,b)\in R^\times\times R$. Sending this automorphism to $\begin{pmatrix}a&b\\0&1\end{pmatrix}$ identifies the automorphism group with the group of all such matrices over $R$. Its order is $2^{2n-3}$.

## Depends on

- [Generalized quaternion group](../is-generalized-quaternion.md)
- [Automorphism group](../../automorphisms/inner-automorphisms-and-characteristic-subgroups/automorphism-group.md)
- [Isomorphism of groups](../../group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md)
- [Unit: an element with a two-sided inverse](../../semigroups-and-monoids/ring-unit.md)

## Proof depends on

- [The automorphism group of a cyclic group of order n is the unit group of Z/nZ](../../automorphisms/inner-automorphisms-and-characteristic-subgroups/automorphisms-of-a-cyclic-group.md)
- [Order of the cyclic generator of a dicyclic group](dicyclic-cyclic-generator-order.md)
- [Order of the elements in the other dicyclic coset](orders-outside-the-cyclic-subgroup.md)
- [Moving a cyclic power past the dicyclic coset generator](dicyclic-coset-multiplication.md)
- [Squares in the other dicyclic coset](dicyclic-coset-squares.md)
- [The generalized quaternion presentation defines a group of order $2^n$](../../presentations-and-decision-problems/presentations-of-standard-groups/generalized-quaternion-presentation-order.md)
- [Homomorphisms out of a presented group (von Dyck's theorem)](../../presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/universal-property-of-presented-groups.md)
- [Euler's totient function](../../../NumberTheory/arithmetic-functions/divisor-totient-functions/euler-s-totient-function/euler-totient.md)

## Expansion

- Existence and uniqueness of the pair $(a,b)\in R^\times\times R$ describing the images of $x$ and $y$ under each automorphism of $Q_{2^n}$.
- Existence and uniqueness of an automorphism of $Q_{2^n}$ sending $x$ to $x^a$ and $y$ to $x^b y$ for each $(a,b)\in R^\times\times R$.

## Sources

Conrad’s proof of Theorem 4.7 (p. 7) uses the conjugation rule of Theorem 3.2, the mapping property of Theorem 3.3 (pp. 2–3), and the coset square computed in the proof of Theorem 4.2(1) (p. 5).

Source: Keith Conrad, [*Generalized quaternions*](https://kconrad.math.uconn.edu/blurbs/grouptheory/genquat.pdf) (PDF SHA-256: `e135c1fb2750d3561c1b145410fba6911b7d1772192b78452b1fc4c73022aec9`), §4, Theorem 4.7 and proof, p. 7.

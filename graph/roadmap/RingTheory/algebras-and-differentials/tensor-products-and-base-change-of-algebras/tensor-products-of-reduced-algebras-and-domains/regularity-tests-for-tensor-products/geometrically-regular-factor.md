# Regularity with a geometrically regular tensor factor

Let $k$ be a field and $A,B$ nonzero commutative $k$-algebras with identity. Call a ring *regular* if it is Noetherian and its localization at every prime is a regular local ring. For a Noetherian local ring $(C,\mathfrak m)$ this local condition is

$$\dim C=\dim_{C/\mathfrak m}(\mathfrak m/\mathfrak m^2).$$

Assume that $A$ is *geometrically regular over $k$*: it is Noetherian and $A\otimes_k E$ is regular for each finite field extension $E/k$. Then

$$
A\otimes_k B\text{ is regular}
\quad\Longleftrightarrow\quad
B\text{ is regular and }A\otimes_k B\text{ is Noetherian}.
$$

It is the tensor product, not just the two factors, that must be Noetherian on the right.

## Depends on

- [Noetherian ring](../../../../noetherian-and-artinian-rings/noetherian-ring.md), [Regular local ring](../../../../local-rings/regular-local-rings/regular-local-ring.md) and [Residue field of a local ring](../../../../local-rings/local-rings-and-residue-fields/residue-field-local-ring.md), for regularity at prime localizations and the field over which the embedding dimension is measured.
- [Tensor products of modules](../../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/README.md), here for the underlying vector spaces of commutative $k$-algebras, with the algebra multiplication on their tensor product.
- Bouchiba–Kabbaj, §2 (pp. 2–3), for geometric regularity tested by finite extensions of the ground field.
- [Krull dimension of a commutative semiring](../../../../local-rings/krull-dimension/krull-dimension.md), for $\dim C$ in the local condition.
- [Degree of a field extension](../../../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/degree-of-a-field-extension.md), for the finite field extensions $E/k$ in geometric regularity.

## Proof depends on

- In the field-extension step of Lemma 2.1 (pp. 3–4), $A\otimes_k L$ is the directed union of $A\otimes_k E$ over the finitely generated subfields $E/k$ of $L$. Noetherianness ensures that each prime of the union is extended from its contraction at some such stage. The proof uses geometric regularity at the finitely generated field stage, not a claim that $L/k$ itself is finite.
- [Regular sequence on a module](../../../../local-rings/regular-sequence.md): Claim 3 (p. 4) uses generators forming a regular sequence for the maximal ideal at the chosen regular local stage. Flat extension of scalars and localization preserve the sequence at the prime in question; the local regularity criterion applies there.
- Tousi–Yassemi, Corollaries 2 and 4, as invoked in Lemma 2.1 (pp. 3–4): regularity descends to the factor, and regularity of $B$ together with regular fibers gives regularity of the tensor product. For a prime $\mathfrak q$ of $B$ the fiber $A\otimes_k\kappa(\mathfrak q)$ is a localization of a quotient of $A\otimes_k B$, so the field-extension step applies under the stated Noetherian hypothesis.

## Expansion

Formalize Lemma 2.1 (pp. 3–4), first for extension fields and then for the residue fields of $B$, keeping the Noetherian condition on the tensor product explicit.

## Sources

- S. Bouchiba and S. Kabbaj, [*Regularity of tensor products of $k$-algebras*](https://doi.org/10.7146/math.scand.a-18000), *Mathematica Scandinavica* **115** (2014), no. 1, 5–19. Locators refer to [arXiv:1202.5615v2](https://arxiv.org/pdf/1202.5615v2): §1, p. 1 (ring and regularity conventions); §2, pp. 2–3 (geometric regularity); Lemma 2.1 and proof, pp. 3–4.

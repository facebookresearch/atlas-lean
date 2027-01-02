# Completing a compositum at a chosen prime

Let $A$ and $B$ be number fields in a common field and put $E=AB$, the subfield they
generate. Let $\mathfrak q$ be a prime of $E$ over a rational prime $p$. Write
$\mathfrak a$ and $\mathfrak b$ for its contractions to the rings of integers of $A$
and $B$. Under the maps on completions induced by the inclusions, the following is an
equality of subfields of $E_{\mathfrak q}$:

$$
E_{\mathfrak q}=A_{\mathfrak a}B_{\mathfrak b}.
$$

More explicitly, for a number field $F$ and a prime $\mathfrak r$ over $p$, every
$\mathbb Q_p$-embedding $\iota:F_{\mathfrak r}\to\overline{\mathbb Q}_p$ into a fixed
algebraic closure has image $\mathbb Q_p(\iota(F))$. If $F/\mathbb Q$ is Galois, this
image is independent of both $\mathfrak r$ and $\iota$. In particular, completing
$A(\zeta_d)$ at a prime over $\mathfrak a$ gives $A_{\mathfrak a}(\zeta_d)$ in that
completion, for any primitive $d$-th root of unity with $d\ge 1$.

## Depends on

- [Rings of integers of number fields](../../number-fields-embeddings/ring-of-integers.md)
- [The field of $p$-adic numbers](../../../p-adic-numbers/p-adic-valuations-norms-and-completion/p-adic-numbers.md)
- [Maps between completions at compatible finite places](../../discriminants-ramification/completions-of-number-fields-at-finite-places/valuation-formula-for-maps-between-finite-place/valuation-adic-completion-map.md)
- [Subfield generated over a base field](../../../../FieldTheory/extensions-and-closure/generated-subfield.md)
- [Finite Galois extensions](../../../../FieldTheory/galois-theory/finite-galois-extensions/galois-extension-characterization.md)
- [Primitive roots of unity](../../../../GroupTheory/semigroups-and-monoids/powers-torsion-and-roots-of-unity/primitive-roots-of-unity/the-primitive-root-condition.md)

## Proof depends on

- [Degree of a finite-place completion](../../discriminants-ramification/completions-of-number-fields-at-finite-places/finrank-adic-completion-eq-ramification.md)
- [Completeness of finite-dimensional subspaces](../../../../Topology/topological-modules/complete-of-finite-dimensional.md)
- [The image of a completion embedding](../../discriminants-ramification/completions-of-number-fields-at-finite-places/extending-an-embedding-of-a-number-field-into-to/range-completion-embedding.md)
- [Finite normal extensions as splitting fields](../../../../FieldTheory/galois-theory/finite-galois-extensions/galois-correspondence-and-fixed-fields/finite-normal-extensions-and-splitting-fields.md)

## Expansion

Identify the two closed subfields for the contracted primes and their compositum. Separate
the closure calculation from independence of the embedding in the normal case.

## Sources

Derived here with the [finite-place conventions](README.md#inertia-and-local-levels).

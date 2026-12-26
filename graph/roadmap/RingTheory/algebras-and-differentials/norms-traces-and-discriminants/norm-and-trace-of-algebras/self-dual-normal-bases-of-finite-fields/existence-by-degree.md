# Which finite extensions admit a self-dual normal basis?

For a prime power $q$ and integer $n\ge1$, the extension $\mathbb F_{q^n}/\mathbb F_q$ admits a self-dual normal basis if and only if one of the following holds:

- $n$ is odd;
- $q$ is even and $n\equiv2\pmod4$.

Self-duality is for the field trace pairing, in a basis given by the conjugates of one element. The ordinary normal basis theorem alone imposes neither of these degree restrictions.

## Depends on

- [The Galois field with pⁿ elements](../../../../../FieldTheory/finite-fields/finite-field-existence.md)
- [Self-duality of a Frobenius normal basis](trace-orthonormal-orbit.md)
- [Normal basis theorem for finite fields](../../../../../Combinatorics/elementary-enumeration/necklaces-over-a-group-with-identity-product/exists-normal-basis-finite-field.md)

## Proof depends on

- [Normal basis theorem for finite fields](../../../../../Combinatorics/elementary-enumeration/necklaces-over-a-group-with-identity-product/exists-normal-basis-finite-field.md)
- [Self-dual generators from the group-algebra equation](normalizing-the-generator.md)
- [The trace Gram element of a normal generator](trace-gram-element.md)

## Expansion

For necessity the source passes self-duality down by the field trace and reduces to the quadratic obstruction in odd characteristic or the quartic obstruction in characteristic two (§1.3). For sufficiency the equation for a fixed normal generator must admit a solution in the allowed degrees; §1.2 constructs one when $n$ is a power of the characteristic (Proposition 1.2) and when $n$ is odd and prime to the characteristic (Lemmas 1.6–1.8), and Lemma 1.1 covers the remaining allowed degrees: the product of self-dual normal generators of coprime degrees $m$ and $n$ is a self-dual normal generator of degree $mn$. The parametrization alone does not establish existence.

## Sources

- Existence criterion recalled (as Lempel–Weinberger's theorem) in F. Arnault, E. J. Pickett and S. Vinatier, [*Construction of self-dual normal bases and their complexity*](https://arxiv.org/pdf/1007.4899v2), arXiv:1007.4899v2 (6 May 2011), Theorem 1, p. 3; their discussion of the construction in §1.2 and the necessity argument in §1.3, pp. 10–11. Published in *Finite Fields and Their Applications* 18 (2012), 458–472.
- Original theorem: A. Lempel and M. J. Weinberger, *Self-complementary normal bases in finite fields*, SIAM J. Discrete Math. 1 (2) (1988), 193–198 (not read; unverified).

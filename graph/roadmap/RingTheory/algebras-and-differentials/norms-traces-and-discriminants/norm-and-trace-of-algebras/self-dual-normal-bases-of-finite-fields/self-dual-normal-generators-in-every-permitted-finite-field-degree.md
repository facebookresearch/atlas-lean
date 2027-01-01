# Self-dual normal generators in every permitted finite-field degree

Let $q$ be a prime power and $n\ge 1$ an integer. Put $k=\mathbb F_q$
and $L=\mathbb F_{q^n}$. There exists an element $\alpha\in L$ whose
conjugates $\alpha^{q^i}$, $0\le i<n$, form a basis of $L$ over $k$ equal
term by term to its dual for $(x,y)\mapsto\operatorname{Tr}_{L/k}(xy)$
if and only if

$$
n\text{ is odd}\quad\text{or}\quad
\bigl(q\text{ is even and }n\equiv 2\pmod 4\bigr).
$$

This includes degree one, with generator $1$. There is no requirement
that $n$ be prime to the characteristic.

## Depends on

- [The Galois field with prime power order](../../../../../FieldTheory/finite-fields/finite-field-existence.md)
- [Self-duality of a Frobenius normal basis](trace-orthonormal-orbit.md)

## Proof depends on

- [Trace descent and the quadratic and quartic obstructions to self-duality](trace-descent-and-the-quadratic-and-quartic-obstructions-to-self-duality.md)
- [Normal basis theorem for finite fields](../../../../../Combinatorics/elementary-enumeration/necklaces-over-a-group-with-identity-product/exists-normal-basis-finite-field.md)
- [The trace Gram element of a normal generator](trace-gram-element.md)
- [Self-dual generators from the group-algebra equation](normalizing-the-generator.md)
- [Chinese remainder theorem as an algebra isomorphism](../../../../ideals-and-constructions/chinese-remainder-theorem-for-polynomial-quotien/quotient-inf-alg-equiv-pi-quotient.md)
- [Cyclicity of finite subgroups of the units of a domain](../../../../../GroupTheory/group-basics/cyclic-groups/finite-subgroup-of-units-of-domain-is-cyclic.md)
- [Subfields of a finite field](../../../../../FieldTheory/finite-fields/structure-of-finite-fields/subfields-correspond-to-divisors.md)
- [Frobenius generates the Galois group of a finite field extension](../../../../../FieldTheory/finite-fields/structure-of-finite-fields/galois-group-is-generated-by-frobenius.md)
- [Summing the Frobenius iterates of a field element](../../../../../FieldTheory/finite-fields/structure-of-finite-fields/trace-as-a-sum-of-frobenius-powers/summing-the-frobenius-iterates-of-a-field-elemen.md)
- [Separability and nonvanishing of the trace](../separability-and-the-trace-pairing.md)
- [A trace test for self-dual normal generators using cyclic offsets](trace-test-for-a-normal-generator.md)

## Expansion

For odd degrees the existence question is solvability of the group-algebra
equation, not just the correspondence between its solutions and generators.
This includes the case of repeated polynomial factors. The permitted even
degrees are products of two and an odd degree in characteristic two.

## Sources

- The criterion is derived here. For the statement attributed to Lempel and
  Weinberger and the construction for powers of the characteristic, odd
  degrees prime to the characteristic and products of coprime degrees, see
  F. Arnault, E. J. Pickett and S. Vinatier,
  [*Construction of self-dual normal bases and their complexity*](https://arxiv.org/pdf/1007.4899v2),
  arXiv:1007.4899v2 (6 May 2011), Theorem 1, p. 3, §1.2 (Proposition 1.2
  and Lemmas 1.6–1.8), and Lemma 1.1 (not read; unverified).
  Published in *Finite Fields and Their Applications* 18 (2012), 458–472 (not read; unverified).
- A. Lempel and M. J. Weinberger, *Self-complementary normal bases in finite
  fields*, SIAM J. Discrete Math. 1 (2) (1988), 193–198 (not read; unverified).

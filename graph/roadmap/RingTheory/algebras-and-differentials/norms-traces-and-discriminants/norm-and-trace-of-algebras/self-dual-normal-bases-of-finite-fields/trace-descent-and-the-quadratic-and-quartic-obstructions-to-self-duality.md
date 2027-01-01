# Trace descent and the quadratic and quartic obstructions to self-duality

Let $q$ be a prime power, $n\ge 1$ an integer, $k=\mathbb F_q$ and
$L=\mathbb F_{q^n}$. Let $\alpha\in L$ and suppose its conjugates
$\alpha^{q^i}$, $0\le i<n$, form a basis of $L$ over $k$ that is its own
dual for the pairing $(x,y)\mapsto\operatorname{Tr}_{L/k}(xy)$, in the
same order.

For every positive divisor $m$ of $n$, put $E=\mathbb F_{q^m}\subseteq L$
and $\beta=\operatorname{Tr}_{L/E}(\alpha)$, the relative field trace.
Then the conjugates $\beta^{q^i}$, $0\le i<m$, form a self-dual normal
basis of $E$ over $k$.
In particular, their pairings satisfy

$$
\operatorname{Tr}_{E/k}\bigl(\beta^{q^i}\beta^{q^j}\bigr)
=\begin{cases}1&i=j,\\0&i\ne j\end{cases}
\qquad (0\le i,j<m).
$$

This holds even when the characteristic divides $n/m$. The possible degrees
are restricted as follows: if $q$ is odd then $2\nmid n$, and if $q$ is
even then $4\nmid n$.

## Depends on

- [The Galois field with prime power order](../../../../../FieldTheory/finite-fields/finite-field-existence.md)
- [Subfields of a finite field](../../../../../FieldTheory/finite-fields/structure-of-finite-fields/subfields-correspond-to-divisors.md)
- [The trace of an algebra element](../algebra-trace.md)
- [Self-duality of a Frobenius normal basis](trace-orthonormal-orbit.md)

## Proof depends on

- [Composition of traces in a tower](../trace-in-a-tower.md)
- [Summing the Frobenius iterates of a field element](../../../../../FieldTheory/finite-fields/structure-of-finite-fields/trace-as-a-sum-of-frobenius-powers/summing-the-frobenius-iterates-of-a-field-elemen.md)
- [A trace test for self-dual normal generators using cyclic offsets](trace-test-for-a-normal-generator.md)

## Expansion

The descent concerns the ordinary relative trace, not a trace divided by
the relative degree. Separate preservation of all pairings from the
obstructions at offset one in degrees two and four.

## Sources

- The trace descent and the two obstructions are derived here. For the
  necessity argument, see F. Arnault, E. J. Pickett and S. Vinatier,
  [*Construction of self-dual normal bases and their complexity*](https://arxiv.org/pdf/1007.4899v2),
  arXiv:1007.4899v2 (6 May 2011), §1.3, pp. 10–11 (not read; unverified).
  Published in *Finite Fields and Their Applications* 18 (2012), 458–472 (not read; unverified).

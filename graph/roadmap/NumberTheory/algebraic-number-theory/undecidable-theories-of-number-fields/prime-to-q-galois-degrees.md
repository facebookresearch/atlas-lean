# Complete $q$-boundedness from finite Galois degrees prime to $q$

Let $L/H$ be a Galois extension of a number field and let $q$ be a rational prime. Suppose $q\nmid [K:H]$ for every number field $K$ between $H$ and $L$ that is Galois over $H$.

Then in every finite tower $H\subseteq M\subseteq N\subseteq L$ of number fields, the ramification index and residue degree of each prime of $N$ above a prime of $M$ are both prime to $q$. In particular all primes of $H$ are completely and hereditarily $q$-bounded in $L$.

## Depends on

- [Number fields and the integral closure of $\mathbb Z$](../number-fields-embeddings/ring-of-integers.md)
- [Degree of a field extension](../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/degree-of-a-field-extension.md)
- [Normal field extension](../../../FieldTheory/galois-theory/finite-galois-extensions/galois-correspondence-and-fixed-fields/normal-field-extension.md)
- [Galois groups and the finite Galois criterion](../../../FieldTheory/galois-theory/finite-galois-extensions/galois-extension-characterization.md)
- [Boundedness of primes by the $q$-part of local degrees](local-degree-boundedness.md)

## Proof depends on

- The Galois degree formula for the number of primes, ramification index and residue degree (`Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn` in Mathlib, `Mathlib/NumberTheory/RamificationInertia/Galois.lean`).

## Sources

- A. Shlapentokh, [*First-order decidability and definability of integers in infinite algebraic extensions of the rational numbers*](https://doi.org/10.1007/s11856-018-1708-y), *Israel Journal of Mathematics* **226** (2018), 579–633. Locations in [arXiv:1307.0743v3](https://arxiv.org/pdf/1307.0743v3): Example 6.2, first paragraph and the local-degree argument immediately following it, p. 28; Definition 4.2 and the observation after it, p. 17.

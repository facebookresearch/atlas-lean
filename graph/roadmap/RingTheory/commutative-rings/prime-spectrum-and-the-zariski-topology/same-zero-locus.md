# Two ideals have the same zero locus exactly when their radicals agree

Let $I,J$ be ideals of a commutative semiring $R$ with identity. For an ideal $K$ write $V_R(K)$ for the set of prime ideals of $R$ containing $K$, and $\sqrt K$ for the ideal of elements some positive power of which belongs to $K$. Then

$$
V_R(I)=V_R(J)\quad\Longleftrightarrow\quad \sqrt I=\sqrt J.
$$

The unit ideal is allowed, with empty zero locus.

## Sources

- The Mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`PrimeSpectrum.zeroLocus_eq_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Spectrum/Prime/Topology.lean#L187) in `Mathlib.RingTheory.Spectrum.Prime.Topology`.

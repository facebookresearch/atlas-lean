# Hilbert's Theorem 90 for Galois extensions

Let $L|K$ be a Galois extension of fields, finite or infinite, and $G = G(L|K)$ its Galois group, a profinite group
with the Krull topology (Mathlib's `krullTopology`). The multiplicative group $L^\times$, with the discrete topology, is a
[discrete $G$-module](../../../../FieldTheory/not-yet-classified/infinite-hilbert90-cohomology/units-top-rep.md), and

$$
H^1(G, L^\times) = 1
$$

for the [continuous cohomology](../continuous-cochain-cohomology/continuous-cohomology.md) of $G$.

## Related topics

- [Cohomology of a profinite group with discrete coefficients](cohomology-with-discrete-coefficients.md): the cohomology of a profinite group with coefficients in a discrete $G$-module, through continuous cochains.

## Sources

- J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., electronic edition, version 2.3
  (May 2020), <https://www.mathi.uni-heidelberg.de/~schmidt/NSW2e/>: Chapter VI, §2, the setting at its
  beginning, p. 343, and Theorem (6.2.1) (Hilbert's Satz 90) with its proof, p. 344.
- R. Sharifi, *Group and Galois Cohomology*, lecture notes, <https://www.math.ucla.edu/~sharifi/groupcoh.pdf>:
  Definition 2.4.1, Example 2.4.2 and Theorem 2.4.3.

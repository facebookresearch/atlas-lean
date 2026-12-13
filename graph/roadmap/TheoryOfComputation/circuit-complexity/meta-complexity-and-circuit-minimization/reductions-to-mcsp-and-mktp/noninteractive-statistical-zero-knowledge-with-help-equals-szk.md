# Non-interactive statistical zero knowledge with help equals SZK

Non-interactive statistical zero knowledge with input-dependent help has exactly the power of interactive statistical zero knowledge:

$$
\mathsf{NISZK}_h=\mathsf{SZK}.
$$

## Expansion

Known unstated proof prerequisites needed before this page is ready for formalization:

- Statistical Difference has an honest-verifier statistical zero-knowledge proof (Sahai–Vadhan).
- Goldreich–Sahai–Vadhan Fact 6.3 reduces Entropy Difference to a conjunction of disjunctions of Entropy Approximation and its complement.

## Depends on

- [Non-interactive statistical zero knowledge with help](noninteractive-statistical-zero-knowledge-with-help.md)
- [Promise-SZK and HVSZK: statistical zero-knowledge proofs for promise problems](../../../randomized-and-quantum-complexity/interactive-proofs/statistical-zero-knowledge-structure/promise-szk-and-hvszk.md)

## Proof depends on

- [Polarized Image Intersection Density is complete for non-interactive statistical zero knowledge with help](polarized-image-intersection-density-is-complete-for-niszk-h.md)
- [Goldreich–Sahai–Vadhan: honest-verifier SZK equals general SZK](../../../randomized-and-quantum-complexity/interactive-proofs/statistical-zero-knowledge-structure/honest-verifier-szk-equals-general-szk.md)
- [The Entropy Difference problem ED](../../../randomized-and-quantum-complexity/interactive-proofs/statistical-zero-knowledge-structure/entropy-difference-problem.md)
- [Goldreich–Vadhan: every HVSZK problem Karp-reduces to Entropy Difference](../../../randomized-and-quantum-complexity/interactive-proofs/statistical-zero-knowledge-structure/every-hvszk-problem-reduces-to-ed.md)
- [Goldreich–Sahai–Vadhan: Statistical Difference from Uniform and Entropy Approximation are NISZK-complete](../../../randomized-and-quantum-complexity/interactive-proofs/statistical-zero-knowledge-structure/sdu-and-ea-niszk-complete.md)

## Proof outline

The inclusion $\mathsf{NISZK}_h\subseteq\mathsf{SZK}$ follows by reducing Image Intersection Density to Statistical Difference and using honest-verifier SZK $=$ general SZK. For the reverse inclusion, the source reduces the $\mathsf{SZK}$-complete Entropy Difference problem to Image Intersection Density through Entropy Approximation, its complement, and closure of $\mathsf{NISZK}_h$ under the required conjunctions and disjunctions.

## Sources

- A. Chailloux, D. F. Ciocan, I. Kerenidis and S. Vadhan, "Interactive and Noninteractive Zero Knowledge are Equivalent in the Help Model", *Theory of Cryptography Conference (TCC 2008)*, Lecture Notes in Computer Science 4948, pp. 501–534, 2008, https://doi.org/10.1007/978-3-540-78524-8_28, Sections 6.2–6.5, Theorem 39.

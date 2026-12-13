# Polarized Image Intersection Density is complete for non-interactive statistical zero knowledge with help

For some fixed constant $k$, **Polarized Image Intersection Density** $\mathrm{PIID}$ is the promise problem on triples $(n,D_0,D_1)$ with $n\ge 1$, where $D_0$ and $D_1$ are Boolean circuits of size at most $n^k$ with $m$ input bits and a common output length. Writing $U_m$ for the uniform distribution on $\{0,1\}^m$:

- a yes-instance satisfies $\Delta(D_0(U_m),D_1(U_m))\le 2^{-n}$;
- a no-instance satisfies

    $$
    \Pr_{x\leftarrow U_m}\bigl[\exists y\in\{0,1\}^m,\ D_1(y)=D_0(x)\bigr]<2^{-n}.
    $$

The problem $\mathrm{PIID}$ is complete for $\mathsf{NISZK}_h$ under polynomial-time reductions between promise problems. Completeness holds also for instances with $m\ge n^\delta$, for a fixed $\delta>0$.

## Depends on

- [Non-interactive statistical zero knowledge with help](noninteractive-statistical-zero-knowledge-with-help.md)
- [Polynomial-time reduction between promise problems](../../../randomized-and-quantum-complexity/local-hamiltonian-problem/promise-reduces.md)
- [Circuit complexity of a Boolean function and truth tables](../../minimum-circuit-size-problem/circuit-complexity-of-a-boolean-function.md)
- [Total variation distance between finite measures](../../../../Probability/convergence-of-measures/total-variation-distance/total-variation-dist.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. On assuming $m\ge n^\delta$: "This can be accomplished by simply adding dummy input variables. It is easy to check that adding dummy variables to both circuits does not change the statistical difference. Similarly, this does not alter the probability that the output produced by a random input to the first circuit is in the support of the second circuit." (Allender–Das, accepted manuscript, Section 4, p. 6; the same words are in ECCC TR14-068, revision 1, §4, p. 5).

## Sources

- M. Ben-Or and D. Gutfreund, "Trading Help for Interaction in Statistical Zero-Knowledge Proofs", *Journal of Cryptology* 16(2):95–116, 2003, https://doi.org/10.1007/s00145-002-0113-0, Section 4.1, Definition 19, Lemma 20, and Theorems 21–22.
- E. Allender and B. Das, "Zero Knowledge and Circuit Minimization", *Information and Computation* 256:2–8, 2017, https://doi.org/10.1016/j.ic.2017.04.004; read in the accepted manuscript, Rutgers University, https://doi.org/10.7282/T38K7CJT, numbering and page numbers of that version: Section 4, the definition of PIID, its completeness for $\mathsf{NISZK}_h$ by Ben-Or and Gutfreund's Lemma 20, and the observation that $m\ge n^\delta$ may be assumed, immediately before Theorem 4, p. 6; also read in ECCC TR14-068, revision 1 (27 June 2014), https://eccc.weizmann.ac.il/report/2014/068/, where the same passage is in §4, pp. 4–5, before Theorem 3.

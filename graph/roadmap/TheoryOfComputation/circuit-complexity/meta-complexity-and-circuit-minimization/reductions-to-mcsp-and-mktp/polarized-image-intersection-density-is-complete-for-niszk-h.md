# Polarized Image Intersection Density is complete for non-interactive statistical zero knowledge with help

**Polarized Image Intersection Density** $\mathrm{PIID}$ depends on a constant $k$. It is the promise problem on triples $(n,D_0,D_1)$ with $n\ge 1$, where $D_0$ and $D_1$ are Boolean circuits of size at most $n^k$ with $m$ input bits and a common number of output bits. Write $U_m$ for the uniform distribution on $\{0,1\}^m$ and $\Delta$ for statistical (total variation) distance:

- a yes-instance satisfies $\Delta(D_0(U_m),D_1(U_m))\le 2^{-n}$;
- a no-instance satisfies

    $$
    \Pr_{x\leftarrow U_m}\bigl[\exists y\in\{0,1\}^m,\ D_1(y)=D_0(x)\bigr]<2^{-n}.
    $$

There is a constant $k$ for which $\mathrm{PIID}$ is complete for $\mathsf{NISZK}_h$ under polynomial-time reductions between promise problems. For that $k$ there is a constant $\delta>0$ such that $\mathrm{PIID}$ restricted to instances with $m\ge n^\delta$ is also complete for $\mathsf{NISZK}_h$.

## Depends on

- [Non-interactive statistical zero knowledge with help](noninteractive-statistical-zero-knowledge-with-help.md)
- [Polynomial-time reduction between promise problems](../../../randomized-and-quantum-complexity/local-hamiltonian-problem/promise-reduces.md)
- [Total variation distance between finite measures](../../../../Probability/convergence-of-measures/total-variation-distance/total-variation-dist.md)

## Proof depends on

None.

## Sources

- M. Ben-Or and D. Gutfreund, "Trading Help for Interaction in Statistical Zero-Knowledge Proofs", *Journal of Cryptology* 16(2):95–116, 2003, https://doi.org/10.1007/s00145-002-0113-0, Section 4.1, Definition 19 (Image Intersection Density, with bounds $1/n^2$), Lemma 20 (its polarization, with bounds $2^{-n}$) and Theorems 21–22 (completeness for $\mathsf{NISZK}|_h$), pp. 106–107.
- E. Allender and B. Das, "Zero Knowledge and Circuit Minimization", *Information and Computation* 256:2–8, 2017, https://doi.org/10.1016/j.ic.2017.04.004; read in the accepted manuscript, the first author's copy dated 27 April 2017, https://people.cs.rutgers.edu/~allender/papers/szk.mcsp.pdf (Rutgers University repository record https://doi.org/10.7282/T38K7CJT), numbering and page numbers of that version: Section 4, the definition of PIID, its completeness for $\mathsf{NISZK}_h$ by Ben-Or and Gutfreund's Lemma 20, and the observation that $m\ge n^\delta$ may be assumed, immediately before Theorem 4, p. 6; also read in ECCC TR14-068, revision 1 (27 June 2014), https://eccc.weizmann.ac.il/report/2014/068/, where the same passage is in §4, pp. 4–5, before Theorem 3.

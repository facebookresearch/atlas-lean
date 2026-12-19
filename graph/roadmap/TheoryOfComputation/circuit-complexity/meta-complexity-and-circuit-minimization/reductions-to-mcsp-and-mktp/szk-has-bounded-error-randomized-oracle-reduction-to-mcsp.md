# SZK reduces to MCSP

Every promise problem with a statistical zero-knowledge proof reduces to MCSP by a bounded-error randomized polynomial-time oracle algorithm:

$$
\mathsf{SZK}\subseteq\mathsf{Promise\text{-}BPP}^{\mathsf{MCSP}}.
$$

Precisely, for every promise problem $(Y,N)\in\mathsf{SZK}$ there is a probabilistic polynomial-time oracle Turing machine $M$ such that $x\in Y$ implies $M^{\mathsf{MCSP}}(x)$ accepts with probability at least $2/3$, while $x\in N$ implies it accepts with probability at most $1/3$. The behavior on inputs outside $Y\cup N$ is unrestricted.

## Depends on

- [Promise-SZK and HVSZK: statistical zero-knowledge proofs for promise problems](../../../randomized-and-quantum-complexity/interactive-proofs/statistical-zero-knowledge-structure/promise-szk-and-hvszk.md)
- [The Minimum Circuit Size Problem MCSP and Gap-MCSP](../../minimum-circuit-size-problem/minimum-circuit-size-problem.md)
- [BPP](../../../complexity-classes/time-and-space-complexity-classes/bpp.md)

## Proof depends on

- [Polarized Image Intersection Density is complete for non-interactive statistical zero knowledge with help](polarized-image-intersection-density-is-complete-for-niszk-h.md)
- [Non-interactive statistical zero knowledge with help equals SZK](noninteractive-statistical-zero-knowledge-with-help-equals-szk.md)
- [Dense KT-random oracles invert polynomial-time functions](kt-random-oracles-invert-polynomial-time-functions.md)
- [Multiplicative Chernoff bounds for independent [0,1]-valued scores](../../../../Probability/concentration-inequalities/chernoff-and-bernoulli-comparison-bounds/multiplicative-chernoff-bounds.md)

## Proof outline

By completeness and $\mathsf{NISZK}_h=\mathsf{SZK}$, it suffices to solve $\mathrm{PIID}$ with an MCSP oracle, on instances with $m\ge n^\delta$. There the circuits have size at most $n^k$, polynomial in their input length $m$, so $f(D_1,x)=D_1(x)$ is computable in time polynomial in $|x|=m$, and the inverter for KT-random oracles applies to it, with an MCSP oracle, with success probability at least $1/q(m)\ge1/q(n^k)$ on $D_1(x)$ for uniform $x$, since $m\le n^k$. On an instance $(n,D_0,D_1)$, repeat the following trial polynomially many times: choose uniform $x$ and inverter coins $s$, set $z=D_0(x)$, run the MCSP-oracle inverter for $D_1$ on $z$, and count a success when the resulting $y$ satisfies $D_1(y)=z$. Accept when at least $\log n$ trials succeed.

On a no-instance, each trial succeeds with probability below $2^{-n}$. On a yes-instance, the output distributions of $D_0$ and $D_1$ are within $2^{-n}$, so the inverter's inverse-polynomial success probability on $D_1(x)$ changes by at most $2^{-n}$ when its target is instead $D_0(x)$. Taking sufficiently many independent trials and applying Chernoff bounds gives error at most $1/3$ in both cases.

## Sources

- E. Allender and B. Das, "Zero Knowledge and Circuit Minimization", *Information and Computation* 256:2–8, 2017, https://doi.org/10.1016/j.ic.2017.04.004; read in the accepted manuscript, the first author's copy dated 27 April 2017, https://people.cs.rutgers.edu/~allender/papers/szk.mcsp.pdf (Rutgers University repository record https://doi.org/10.7282/T38K7CJT), numbering and page numbers of that version: Section 4, Theorem 4 and its proof, pp. 6–7.

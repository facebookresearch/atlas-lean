# Non-interactive statistical zero knowledge with help

A promise problem $\Pi=(\Pi_{\mathrm{yes}},\Pi_{\mathrm{no}})$ is in $\mathsf{NISZK}_h$ if there are a probabilistic polynomial-time dealer $D$, a computationally unbounded prover $P$, a probabilistic polynomial-time verifier $V$, a probabilistic polynomial-time simulator $S$, and a negligible function $\mu$ with the following properties. On input $x$, the dealer samples a shared help string $\sigma\leftarrow D(x)$, the prover sends the single message $\pi=P(x,\sigma)$, and the verifier accepts or rejects from $(x,\sigma,\pi)$:

1. if $x\in\Pi_{\mathrm{yes}}$, then $V(x,\sigma,P(x,\sigma))$ accepts with probability at least $2/3$;
2. if $x\in\Pi_{\mathrm{no}}$, then for every prover strategy $P^*$, $V(x,\sigma,P^*(x,\sigma))$ accepts with probability at most $1/3$;
3. if $x\in\Pi_{\mathrm{yes}}$, then the statistical distance between $S(x)$ and the real transcript $(\sigma,P(x,\sigma))$ is at most $\mu(|x|)$.

The probabilities are over the coins of the dealer, prover, and verifier. Unlike the [common-random-string model](../../../randomized-and-quantum-complexity/interactive-proofs/statistical-zero-knowledge-structure/niszk-common-random-string.md), the help distribution $D(x)$ may depend on the statement $x$.

## Depends on

- [Promise-SZK and HVSZK: statistical zero-knowledge proofs for promise problems](../../../randomized-and-quantum-complexity/interactive-proofs/statistical-zero-knowledge-structure/promise-szk-and-hvszk.md)
- [Total variation distance between finite measures](../../../../Probability/convergence-of-measures/total-variation-distance/total-variation-dist.md)

## Proof depends on

None.

## Sources

- M. Ben-Or and D. Gutfreund, "Trading Help for Interaction in Statistical Zero-Knowledge Proofs", *Journal of Cryptology* 16(2):95–116, 2003, https://doi.org/10.1007/s00145-002-0113-0, Section 2.4, Definitions 7–8, pp. 99–100, which use the strict bounds $>2/3$ and $<1/3$.
- A. Chailloux, D. F. Ciocan, I. Kerenidis and S. Vadhan, "Interactive and Noninteractive Zero Knowledge are Equivalent in the Help Model", *Theory of Cryptography Conference (TCC 2008)*, Lecture Notes in Computer Science 4948, pp. 501–534, 2008, https://doi.org/10.1007/978-3-540-78524-8_28, Section 3, Definition 21 (the help model, with the bounds $\ge2/3$ and $\le1/3$ used here), p. 512, and Section 4.1, Definition 31 (its one-message restriction $\mathsf{NISZK}_h$, with the common-random-string model as the case of a uniform help string), p. 514.

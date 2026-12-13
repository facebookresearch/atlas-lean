# Randomized heuristic schemes for distributional decisions

Let $L$ be a language of bit strings, let $L(x)$ be its membership bit, and let $D=(D_n)_{n\ge 1}$ be an ensemble of finite distributions on bit strings. The distributional problem $(L,D)$ belongs to $\mathsf{HeurBPP}$ if a single randomized algorithm $A$ and a polynomial $p$ satisfy the following conditions for every $n$ and every error parameter $0<\delta\le 1$:

- On every $x$ in the support of $D_n$, the algorithm $A(x;n,\delta)$ runs in time at most $p(n/\delta)$.
- The mass of inputs on which $A$ has error probability at least $1/4$ is at most $\delta$:

    $$
    \Pr_{x\sim D_n}\!\left[\Pr_A[A(x;n,\delta)\ne L(x)]\ge \tfrac14\right]\le\delta.
    $$

The inner probability is over the algorithm's coins for a fixed input. Thus the scheme may return a wrong answer, not just report failure, on exceptional inputs.

## Depends on

- [Probabilistic polynomial-time Turing machines](../../../../ComputerScience/cryptography/security-games/asymptotic-security/probabilistic-polynomial-time-turing-machines.md)

## Proof depends on

None.

## Sources

- A. Bogdanov and L. Trevisan, *Average-Case Complexity*, Foundations and Trends in Theoretical Computer Science 2 (2006), Definition 14 for the nested probability bound and the heuristic scheme following Definition 11 for the running time. <https://arxiv.org/pdf/cs/0606037v3>
- S. Hirahara and M. Nanashima, *A Sharp Characterization of Pessiland*, ECCC TR26-052, revision 1 (2026), §1.1 after Corollary 1.4, for the error-prone convention. <https://eccc.weizmann.ac.il/report/2026/052/revision/1/download/>

# Iterated real halting is undecidable with the real halting oracle

Let $\mathbb H$ be the Blum–Shub–Smale (BSS) halting problem. The iterated halting problem $\mathbb H^{\mathbb H}$ consists of the pairs $(\langle\mathcal M\rangle,\vec x)$ for which the oracle BSS machine $\mathcal M$ with oracle $\mathbb H$ halts on the finite real input vector $\vec x$.

A BSS machine with oracle $\mathbb H$ can semidecide $\mathbb H^{\mathbb H}$, but no such machine can semidecide its complement. In particular, no BSS machine with oracle $\mathbb H$ decides $\mathbb H^{\mathbb H}$.

## Depends on

- [Blum-Shub-Smale machines and their halting problems](blum-shub-smale-machines-their-halting-problems.md)

## Proof depends on

None.

## Sources

- T. Gärtner and M. Ziegler, [*Real Analytic Machines and Degrees*](https://doi.org/10.4204/EPTCS.24.12), *Electronic Proceedings in Theoretical Computer Science* 24 (2010), 77–91, [conference version](https://arxiv.org/abs/1006.0398v1), “On the Convergence Problem,” last sentence of the proof of the corollary: the authors explicitly distinguish the relative semidecidability of the iterated halting problem from that of its complement.
- T. Gärtner and M. Ziegler, [*Real Analytic Machines and Degrees: A Topological View on Algebraic Limiting Computation*](https://arxiv.org/abs/1006.0398v3), *Logical Methods in Computer Science* 7(3:11), 2011, Fact 1.3(c) (the iterated oracle halting problem) and Example 1.5(a) (the real halting problem).

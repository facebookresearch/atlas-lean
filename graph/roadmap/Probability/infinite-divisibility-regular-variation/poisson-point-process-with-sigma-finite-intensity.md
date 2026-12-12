# Poisson point process with σ-finite intensity

Let $(S, \mathcal B)$ be a measurable space and $\nu$ a σ-finite measure on it. A family of random variables $N_t(B)$, $t \ge 0$, $B \in \mathcal B$, on a probability space is a Poisson point process of intensity $\nu$ if:

1. $B \mapsto N_t(B)(\omega)$ is a counting measure on $S$ for every $t \ge 0$ and $\omega$;
2. for disjoint $B_1, \dots, B_n \in \mathcal B$ the processes $(N_t(B_1))_{t \ge 0}, \dots, (N_t(B_n))_{t \ge 0}$ are independent;
3. for every $B \in \mathcal B$ with $\nu(B) < \infty$, $(N_t(B))_{t \ge 0}$ is a [Poisson process](../point-processes/poisson-processes/is-poisson-process.md) of rate $\nu(B)$.

## Depends on

- [Poisson process](../point-processes/poisson-processes/is-poisson-process.md): item 3.

## Proof depends on

This page gives a definition; there is no proof.

## Sources

- A. Eberle, *Stochastic Analysis*, lecture notes, University of Bonn, version of November 1, 2019, <https://wt.iam.uni-bonn.de/fileadmin/WT/Inhalt/people/Andreas_Eberle/StoAn_19/StochasticAnalysis2019.pdf>, Section 2.1, Definition 2.1 (Poisson point processes).

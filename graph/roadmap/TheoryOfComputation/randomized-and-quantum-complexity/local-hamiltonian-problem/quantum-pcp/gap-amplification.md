# Quantum PCP by gap amplification

Aharonov, Arad and Vidick ask whether there are fixed constants $k$, $d$ and $\gamma>0$ for which the following promise problem is QMA-hard under **quantum polynomial-time reductions**. The input describes $H=\sum_{i=1}^m H_i$ on $n$ particles of dimension $d$, with $m\ge 1$ Hermitian terms of operator norm at most one, each supported on at most $k$ particles. Given thresholds $a<b$ with $b-a\ge\gamma m$, decide whether the smallest eigenvalue of $H$ is at most $a$ or at least $b$, promised one or the other.

In the survey's gap-amplification formulation, the reduction starts with a local Hamiltonian whose absolute promise gap is inverse polynomial or larger. With constant nonzero success probability it outputs another local Hamiltonian with thresholds $a',b'$ and $m'$ terms such that $b'-a'\ge\gamma m'$. It must preserve both cases: a yes input gives ground energy at most $a'$, and a no input gives ground energy at least $b'$. The existence of such a reduction is the conjecture, not a property of an individual Hamiltonian.

## Depends on

- [The relative promise gap for local Hamiltonians](relative-promise-gap.md)
- [QMA for promise problems](../qmapromise.md)

## Proof depends on

None.

## Sources

- D. Aharonov, I. Arad and T. Vidick, [*The Quantum PCP Conjecture*](https://arxiv.org/abs/1309.7495v1) (2013), Definition 1.1 and §1.2, Conjecture 1.3 and the paragraph following it.

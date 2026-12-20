# Somewhere acceptance of infinite pictures

Let $T=(\mathcal A,F)$ consist of a tiling system $\mathcal A=(Q,\Sigma,\Delta)$ and a set $F\subseteq Q$ of accepting states. Its **E-recognized language** $L^E(T)$ is the set of $\omega$-pictures $p\in\Sigma^{\omega,\omega}$ for which there exists a run $\rho$ of $\mathcal A$ on $p$ with at least one position $v\in\omega\times\omega$ such that $\rho(v)\in F$. A language is E-recognizable if it equals $L^E(T)$ for some such $T$.

## Depends on

- [Runs of tiling systems on infinite pictures](runs-of-tiling-systems.md)

## Proof depends on

None.

## Sources

- Olivier Finkel, “Highly Undecidable Problems about Recognizability by Tiling Systems,” *Fundamenta Informaticae* 91(2), 305–323 (2009), [doi:10.3233/FI-2009-0045](https://doi.org/10.3233/FI-2009-0045). Definition 2.1 (global acceptance) in [arXiv:0811.3704v1](https://arxiv.org/abs/0811.3704v1).

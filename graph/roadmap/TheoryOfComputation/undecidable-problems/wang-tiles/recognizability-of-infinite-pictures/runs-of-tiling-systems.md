# Runs of tiling systems on infinite pictures

Let $\Sigma$ be a finite alphabet with border symbol $\#\notin\Sigma$, and write $\widehat\Sigma=\Sigma\cup\{\#\}$. A tiling system $\mathcal A=(Q,\Sigma,\Delta)$ has a finite state set $Q$ and a finite set $\Delta\subseteq(\widehat\Sigma\times Q)^4$ of allowed $2\times 2$ tiles.

A **run** of $\mathcal A$ on an $\omega$-picture $p$ is a map $\rho:\omega\times\omega\to Q$. Writing $c(i,j)=(p(i,j),\rho(i,j))$, it must satisfy, for every $i,j\geq0$,

$$
\begin{pmatrix}c(i,j+1)&c(i+1,j+1)\\ c(i,j)&c(i+1,j)\end{pmatrix}\in\Delta.
$$

## Depends on

- [Infinite pictures over a finite alphabet](infinite-pictures.md)

## Proof depends on

None.

## Sources

- Olivier Finkel, “Highly Undecidable Problems about Recognizability by Tiling Systems,” *Fundamenta Informaticae* 91(2), 305–323 (2009), [doi:10.3233/FI-2009-0045](https://doi.org/10.3233/FI-2009-0045). §2, tiling systems, tile order and runs on $\omega$-pictures in [arXiv:0811.3704v1](https://arxiv.org/abs/0811.3704v1).

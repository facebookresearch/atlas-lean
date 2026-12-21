# Kallenberg's convergence criterion for point processes

Convergence of void probabilities together with convergence of mean counts suffices for weak convergence of point processes to a simple limit.

**Theorem (Kallenberg).** Let $\mathbb X$ be a locally compact second-countable Hausdorff space, let $N_1,N_2,\dots$ be point processes on $\mathbb X$ and $N$ a simple point process on $\mathbb X$, and let $\mathcal U$ be a dissecting ring of relatively compact Borel sets $U$ with $N(\partial U)=0$ almost surely. Suppose that for every $U\in\mathcal U$,

$$\lim_{n\to\infty}\Pr(N_n(U)=0)=\Pr(N(U)=0),\qquad\limsup_{n\to\infty}\mathbb E N_n(U)\le\mathbb E N(U)<\infty .$$

Then $N_n$ converges in distribution to $N$ in the vague topology.

## Expansion

Show tightness of the sequence from boundedness of mean counts on relatively compact sets. Prove that any subsequential limit has the same void probabilities on the dissecting ring as N, using that the boundary of each set is a.s. not charged. Use the mean-count bound to show the limit is simple, and conclude by Renyi's theorem that the limit equals N in law.

## Depends on

- [Poisson point process with finite intensity](../poisson-point-processes/poisson-point-process.md)

## Proof depends on

- [Renyi's theorem: void probabilities determine simple point processes](renyi-void-probability-theorem.md)
- [Prokhorov's theorem: tight sets of probability measures are relatively compact](../../convergence-of-measures/prokhorov-theorem-on-a-polish-space.md)

## Sources

- O. Kallenberg, Characterization and convergence of random measures and point processes, Zeitschrift fur Wahrscheinlichkeitstheorie und verwandte Gebiete 27 (1973), 9-21, <https://doi.org/10.1007/BF00736004>.
- O. Kallenberg, Random Measures, Theory and Applications, Springer (2017), Chapter 4, <https://doi.org/10.1007/978-3-319-41598-7>.

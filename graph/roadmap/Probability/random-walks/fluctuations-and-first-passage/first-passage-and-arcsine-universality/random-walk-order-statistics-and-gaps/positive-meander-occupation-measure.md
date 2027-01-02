# Positive-meander occupation measure

Let $S_0=0$ and $S_n=S_{n-1}+X_n$ for integers $n\ge1$, where the real increments $X_n$ are independent and identically distributed with a continuous symmetric probability density. For a real parameter $0\le s\le1$, define the positive-meander occupation measure $M_s$ on $[0,\infty)$ by assigning to each Borel set $B\subseteq[0,\infty)$ the mass

$$
M_s(B)=\delta_0(B)+\sum_{n=1}^{\infty}s^n\mathbb P(S_n\in B,\ S_j>0\text{ for every }1\le j\le n),
$$

where $\delta_0$ is the unit point mass at zero. The terms are unconditioned probabilities. Only the time-zero term charges $\{0\}$.

## Depends on

- [Independence of σ-fields, random variables and events](../../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)

## Proof depends on

None.

## Sources

- C. Godrèche and J.-M. Luck, “New insights into the distribution of the topmost gap in random walks and Lévy flights,” J. Stat. Mech. (2025), 073207, arXiv:2502.18391v2, §2, Eqs. (9)–(10) and the visit-count interpretation following Eq. (11), pp. 4–5.
- S. N. Majumdar, P. Mounaix, and G. Schehr, “On the gap and time interval between the first two maxima of long random walks,” J. Stat. Mech. (2014), 09013, arXiv:1405.1222v2, §II, Eqs. (14), (18), and (22); Appendix A, Eq. (A8) and the convention for the point mass at zero.

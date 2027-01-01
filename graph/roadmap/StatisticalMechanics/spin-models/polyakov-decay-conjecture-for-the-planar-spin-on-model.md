# Polyakov's conjecture for the planar spin O(n) model

For every integer $n \ge 3$ and every $\beta \in [0, \infty)$ there are constants $C_{n,\beta}, c_{n,\beta} > 0$,
independent of $L$, such that in the [spin $O(n)$ model](spin-on-model-on-a-finite-graph.md) on the planar
torus $\mathbb{T}_L^2$ at inverse temperature $\beta$

$$
\rho_{x,y} \le C_{n,\beta} \exp(-c_{n,\beta} \|x - y\|_1) \qquad \text{for all } L \ge 1 \text{ and all } x, y \in V(\mathbb{T}_L^2).
$$

This is a conjecture. For $\beta < \tfrac12 \log \tfrac32$ it holds by
[Exponential decay of correlations of the spin O(n) model at high temperature](high-temperature-decay-of-the-spin-on-model.md), with constants that do not depend on $n$. For the
infinite-volume Gibbs measures on $\mathbb{Z}^d$ with $d \le 2$, the invariance under rotations at every
positive temperature is the subject of
[Mermin–Wagner theorem in dimensions d <= 2](../continuous-spin-and-continuum-models/mermin-wagner-and-continuous-spins/mermin-wagner-theorem.md).

## Expansion

A good expansion first checks the statement against Section 2.2 of the source by Peled and Spinka. It
then finds the exact theorem of Ding, Huang and Yang, compares its setting with the torus, and records the
status of the conjecture once a refereed proof is available.

## Depends on

- [Spin O(n) model on a finite graph and on the planar torus](spin-on-model-on-a-finite-graph.md)

## Sources

- R. Peled and Y. Spinka, "Lectures on the spin and loop $O(n)$ models", in V. Sidoravicius (ed.),
  *Sojourns in Probability Theory and Statistical Physics – I*, Springer (2019), 246–320,
  <https://doi.org/10.1007/978-981-15-0294-1_10>, Section 2.2 (not read; unverified).
- J. Aru, C. Garban and A. Sepúlveda, "Percolation for 2D classical Heisenberg model and exit sets of
  vector valued GFF", Communications in Mathematical Physics 406 (2025), article 37,
  <https://doi.org/10.1007/s00220-024-05208-y>, Section 1, for the open status (not read; unverified).
- J. Ding, F. Huang and P. Yang, "Exponential decay for the two-dimensional Heisenberg model",
  arXiv:2611.04908v1 (2026), <https://arxiv.org/abs/2611.04908v1>, abstract, an unrefereed preprint, for a
  claimed proof (not read; unverified).
- OpenAI, "Exponential decay in two-dimensional classical $O(n)$ models", manuscript dated 23 September
  2026, for a claimed proof (not read; unverified).

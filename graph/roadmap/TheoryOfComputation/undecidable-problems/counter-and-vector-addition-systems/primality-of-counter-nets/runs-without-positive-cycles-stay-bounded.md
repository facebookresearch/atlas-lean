# Without $>0$ cycles, a one-letter run of a one-counter net stays bounded

Let $\mathcal V=(\Sigma,Q,Q_0,\delta,F)$ be a $1$-dimensional [counter net](counter-nets.md),
and let $W$ be the largest positive effect of a transition of $\mathcal V$, with $W=0$ when no
transition has a positive effect. Fix a letter $\sigma\in\Sigma$, a length $N\in\mathbb N$
and a configuration $(q,n)$ of $\mathcal V$. If a run of $\mathcal V$ that starts in $(q,n)$
and reads $\sigma^N$ has no [$>0$ cycle](cycles-in-runs-of-one-counter-nets.md), then each of its
counter values is at most $n+W|Q|$.

## Depends on

- [Counter nets](counter-nets.md)
- [Cycles in runs of one-counter nets](cycles-in-runs-of-one-counter-nets.md)

## Proof depends on

- [A map to a smaller finite set has a collision](../../../../Combinatorics/elementary-enumeration/pigeonhole-principle/a-map-to-a-smaller-finite-set-has-a-collision.md):
  two of $|Q|+1$ positions of the run carry the same state.

Its proof also uses the inputs listed under Expansion.

## Expansion

This node is still to be broken down. A good expansion states and links the step, adapted
from the source's proof, that has no page: if the counter values of a run start at $n$, rise by at most
$W$ per step and exceed $n+W|Q|$, then at no fewer than $|Q|+1$ positions the counter value
exceeds every earlier one.

## Sources

- Shaull Almagor, Guy Avni, Henry Sinclair-Banks and Asaf Yeshurun, "Dimension-Minimality and Primality of Counter Nets", in *Foundations of Software Science and Computation Structures (FoSSaCS 2024)*, Lecture Notes in Computer Science, Springer, 2024, pp. 229–249, doi:[10.1007/978-3-031-57231-9_11](https://doi.org/10.1007/978-3-031-57231-9_11) (not read; unverified); read in arXiv:2307.14492v2 ([arXiv](https://arxiv.org/abs/2307.14492v2)), whose numbering and pages are used: Lemma 1, p. 7, and its proof, Appendix A.2, pp. 20–21. The case $W=0$, for nets with no positive-effect transition, is derived here.

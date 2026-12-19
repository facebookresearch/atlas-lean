# Counter bound without a positive cycle

Let $V$ be a one-counter net with state set $Q$, and let $W$ be its maximal positive transition update. Fix a configuration $(q,n)$, an input letter $\sigma$, and $N\in\mathbb N$. Consider a run on $\sigma^N$ from $(q,n)$ whose counter stays nonnegative. If the run traverses no cycle of positive effect, its counter never exceeds $n+W|Q|$. A cycle is a nonempty segment returning to the same control state; its effect is its final counter value minus its initial one.

## Depends on

- [Counter nets](counter-nets.md)
- [Runs of a counter net](is-run.md)

## Proof depends on

No further counter-net prerequisites.

## Sources

- S. Almagor, G. Avni, H. Sinclair-Banks and A. Yeshurun, [*Dimension-Minimality and Primality of Counter Nets*](https://doi.org/10.1007/978-3-031-57231-9_11), FoSSaCS 2024, §2, p. 232, and §4.2, Lemma 1, p. 235; [full version](https://arxiv.org/abs/2307.14492v2), Appendix A.2 (proof).

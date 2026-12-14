# Maximal couplings realize statistical distance

Let $\mu, \nu$ be discrete probability distributions on an arbitrary set $\alpha$, possibly infinite, and let $d = \sum_{a \in \alpha}\big(\mu(a) - \nu(a)\big)_+$. A [coupling](../../convergence-of-measures/total-variation-and-couplings-on-finite-spaces/is-coupling.md) of $\mu$ and $\nu$ is a discrete distribution $\omega$ on $\alpha \times \alpha$ with marginals $\mu$ and $\nu$, and its disagreement probability is $\omega(\{(a,b) : a \ne b\})$. Then:

- some coupling has disagreement probability $d$, and every coupling has disagreement probability at least $d$;
- $d = \sup_{S \subseteq \alpha}\big(\mu(S) - \nu(S)\big)$;
- for every $\varepsilon \in [0, \infty]$, $\mu$ and $\nu$ are [coupled within](approximate-coupling.md) $\varepsilon$, that is, some coupling has disagreement probability at most $\varepsilon$, if and only if $\mu(S) \le \nu(S) + \varepsilon$ for every $S \subseteq \alpha$;
- when $\alpha$ is finite, $d$ is the [total variation distance](../../markov-chains/mixing-times-of-markov-chains/tv-dist.md) $\frac12\sum_{a \in \alpha}|\mu(a) - \nu(a)|$, so this is the minimum disagreement probability over all couplings.

## Sources

- D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, "Markov Chains and Mixing Times", American Mathematical Society, 2nd ed., 2017, §§4.1–4.2, Propositions 4.2 and 4.7 and their proofs, pp. 48–52, <https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=64>. The book treats finite state spaces; the discrete laws here can have infinite support.

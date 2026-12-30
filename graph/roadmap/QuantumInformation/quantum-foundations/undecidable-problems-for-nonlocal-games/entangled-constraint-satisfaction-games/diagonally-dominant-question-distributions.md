# Diagonally dominant question distributions

Let $Q$ be a nonempty finite question set, let $\pi$ be a [probability distribution](../../../../Probability/foundations/probability-measures/is-probability-measure.md) on $Q\times Q$, and let $C>0$ be real. Write $\pi_1$ and $\pi_2$ for its two marginals:

$$
\pi_1(q)=\sum_{r\in Q}\pi(q,r),\qquad
\pi_2(q)=\sum_{r\in Q}\pi(r,q).
$$

The distribution is *$C$-diagonally dominant* if, for every $q\in Q$,

$$
\pi(q,q)\ge C\max\{\pi_1(q),\pi_2(q)\}.
$$

The condition applies also at questions of zero marginal probability and does not require $\pi$ to be symmetric.

## Depends on

- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)

## Proof depends on

None.

## Expansion

Determine the largest admissible $C$ for each of the [uniform and diagonally weighted question distributions](independent-set-games.md) on $[t]\times[t]$ for every positive integer $t$.

## Sources

- (Mančinska, Spaas, Spirig and Vernooij, 2025, arXiv:2505.05253v2, §2.2).

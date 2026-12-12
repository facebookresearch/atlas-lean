# Online learning algorithm on the simplex

An online learning algorithm on the probability
simplex $\Delta_n$ gives, for every loss sequence $\ell : \mathbb{N} \to \mathbb{R}^n$, a mixed
strategy $x_t \in \Delta_n$ (`play ℓ t`) for every round $t$; the strategy of round $t$
depends only on the losses $\ell_0, \dots, \ell_{t-1}$ of the earlier rounds. Round $0$ gives
the initial strategy, and $\ell_0$ is the initial prediction, which the losses
$\ell_1, \ell_2, \dots$ of the rounds $1, 2, \dots$ follow.

## Sources

- introduced here.

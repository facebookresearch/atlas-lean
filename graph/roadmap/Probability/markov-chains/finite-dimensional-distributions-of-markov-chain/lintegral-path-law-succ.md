# First-step formula for the finite-horizon law, nonnegative integrands

Let the set
$S$ of states be finite and the reward laws $q(s', s)$ be finite measures. For every horizon
$n$, starting state $s$ and measurable function $F$, with values in $[0, \infty]$, of the states
$x_0, \dots, x_{n+1}$ and the rewards $r_0, \dots, r_n$, the integral of $F$ against
`pathLaw P q (n + 1) s` is the sum over $s'$ of $P(s', s)$ times the integral, against the
product of $q(s', s)$ (the first reward $r$) and `pathLaw P q n s'` (the states and rewards of
the rest of the path), of $F$ at the path that starts at $s$, pays $r$ and continues as the
rest; $P(s', s)$ is read as $0$ when it is negative.

## Sources

- derived here.

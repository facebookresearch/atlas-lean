# Cylinder probabilities of the finite-horizon law

Let the set $S$ of states be finite,
with the discrete σ-algebra, and let the reward measures $q(s', s)$ be finite. For every
horizon $n$, starting state $s$, states $x_0, \dots, x_n$ and measurable sets
$B_0, \dots, B_{n-1}$ of rewards, the `pathLaw P q n s`-measure of the paths whose states are
$x_0, \dots, x_n$ and whose rewards satisfy $r_t \in B_t$ is
$[x_0 = s] \prod_{t\lt n} P(x_{t+1}, x_t) \, q(x_{t+1}, x_t)(B_t)$, with $P(x_{t+1}, x_t)$ read as
$0$ when it is negative.

## Sources

- derived here, by induction on $n$.

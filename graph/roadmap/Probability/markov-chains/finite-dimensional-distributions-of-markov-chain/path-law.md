# Finite-horizon law of a Markov chain with transition rewards

For a real matrix $P$
on a finite set $S$ of states ($P(s', s)$, the entry `P s' s`, for a move from $s$ to $s'$,
read as $0$ where it is negative), measures $q(s', s)$ (`q s' s`) on the rewards of the
transitions, a horizon $n$ and a starting state $s$, the measure on
`(Fin (n + 1) → S) × (Fin n → ℝ)` (the states $x_0, \dots, x_n$ and the rewards
$r_0, \dots, r_{n-1}$) defined by recursion on $n$: the point mass at the one-state path $(s)$
for $n = 0$, and for $n + 1$ the sum over $s'$ of $P(s', s)$ times the image of the product of
$q(s', s)$ and `pathLaw P q n s'` under putting $s$ in front of the states and the first reward
in front of the rewards.

## Sources

- introduced here.

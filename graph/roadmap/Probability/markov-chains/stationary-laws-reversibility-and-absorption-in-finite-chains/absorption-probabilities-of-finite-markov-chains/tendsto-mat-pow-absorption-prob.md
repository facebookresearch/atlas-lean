# Convergence to the absorption probability

For a stochastic matrix $P$ on the states
$\{0, \dots, M\}$, an absorbing state $a$ ($P(a, a) = 1$) and a state $i$, the $t$-step
transition probability $P^t(i, a)$ converges, as $t \to \infty$, to `absorptionProb P i a`.

## Sources

- derived here, from `Matrix.tendsto_pow_apply_of_absorbing` and `matPow_eq_pow`.

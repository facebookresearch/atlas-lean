# Expected jumps and time in a state of a finite chain, given its end state

Let $Q$ be a
rate matrix on a finite type and $i$ a state. Let $X$ be the chain with generator $Q$ started at
$i$, with jump chain $Y$ and jump times $T$, built from i.i.d. steps (`ctmcPath`, `ctmcJumpChain`
and `ctmcJumpTime` under `ctmcInputMeasure`), and let $P(s) = e^{sQ}$ (`ctmcTransition`). Let $j$
be a state and $t \ge 0$. For states $a \ne b$, let $N_{ab}(t)$ be the number, in $[0, \infty]$,
of indices $n \ge 0$ with $Y_n = a$, $Y_{n+1} = b$ and $T_{n+1} \le t$ (`ctmcJumpCount`). For a
state $a$, let $R_a(t) = \int_0^t \mathbf 1[X_s = a]\,ds$ (`ctmcOccupationTime`). Then:

1. for all states $a \ne b$, $\mathbb E\big[N_{ab}(t)\,\mathbf 1[X_t = j]\big]
   = q_{ab} \int_0^t P_{ia}(s)\, P_{bj}(t-s)\, ds$, with a lower Lebesgue integral on the left;
   if $P_{ij}(t) > 0$, then under the law of the chain conditioned on $X_t = j$
   (`ProbabilityTheory.cond`), $\mathbb E[N_{ab}(t)] = q_{ab} \int_0^t P_{ia}(s)\, P_{bj}(t-s)\, ds
   / P_{ij}(t)$; and $\mathbb E\big[N_{ab}(t)\,\mathbf 1[X_t = j]\big]$ is the $(i, j)$ entry of
   $q_{ab} \int_0^t e^{sQ} E_{ab}\, e^{(t-s)Q}\, ds$, where $E_{ab}$ is the matrix whose only
   nonzero entry is a $1$ at $(a, b)$ (`Matrix.single`) and the integral is taken entrywise;
2. for every state $a$, $\mathbb E\big[R_a(t)\,\mathbf 1[X_t = j]\big]
   = \int_0^t P_{ia}(s)\, P_{aj}(t-s)\, ds$, and if $P_{ij}(t) > 0$, then under the law of the
   chain conditioned on $X_t = j$, $\mathbb E[R_a(t)] = \int_0^t P_{ia}(s)\, P_{aj}(t-s)\, ds
   / P_{ij}(t)$.

## Sources

- V. N. Minin and M. A. Suchard, "Fast, accurate and simulation-free stochastic mapping", *Philosophical Transactions of the Royal Society B* 363 (2008), 3985–3995, §2: the formulas for $\mathbb E\big[N_{ab}(t)\,\mathbf 1[X_t = j]\big]$ and $\mathbb E\big[R_a(t)\,\mathbf 1[X_t = j]\big]$ and the matrix form are the $(i, j)$ entries of its equations (2.3) and (2.11) for its local expectations (2.2), with the label set $L = \{(a, b)\}$ and the reward vector of the state $a$; the source credits (2.3) to Ball and Milne (2005). Derived here: the conditional forms given $X_t = j$, and the jump formulas for the count above, of the jumps of the jump chain by time $t$; the source counts the transitions of the path during $[0, t)$.

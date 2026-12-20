# Number of jumps from one state to another

For a matrix $Q$, states $i$, $a$ and $b$, a
time $t \ge 0$ and a step sequence $\omega$, let $Y$ be the jump chain (`ctmcJumpChain`) and $T$
the jump times, in $[0, \infty]$ (`ctmcJumpTime`), of the chain started at $i$ driven by
$\omega$, with $T_0 = 0$. The count is the number, in $[0, \infty]$, of indices $n \ge 0$ with
$Y_n = a$, $Y_{n+1} = b$ and $T_{n+1} \le t$. It is $\infty$ when infinitely many indices
qualify.

## Sources

- introduced here, for the number $N_L(t)$ of labelled transitions of V. N. Minin and M. A. Suchard, *Philosophical Transactions of the Royal Society B* 363 (2008), 3985–3995, §1, equation (1.3), with the single label $L = \{(a, b)\}$; the source counts the transitions of the path during $[0, t)$.

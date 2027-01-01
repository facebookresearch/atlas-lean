# Eventual agreement of two processes

Let $(U_n)_{n\ge 0}$ and $(W_n)_{n\ge 0}$ be real-valued processes on a common probability space, indexed by the nonnegative integers. They **eventually agree almost surely** if there exists a measurable random variable $\tau$ with values in $\{0,1,2,\ldots\}\cup\{\infty\}$, finite with probability one, such that on one event of probability one, $U_n=W_n$ for every integer $n>\tau$. The cutoff need not be a stopping time.

If, in addition, $(W_n)_{n\ge 0}$ is stationary and ergodic, then $(U_n)_{n\ge 0}$ is said to be **coupled with** $(W_n)_{n\ge 0}$ in the sense of Györfi and Morvai. Requiring a nonnegative integer cutoff does not change this condition: a finite real cutoff may be rounded up and replaced by zero if negative.

## Depends on

- [Stationary ergodic sequences and their shifts](stationary-ergodic-sequences-and-their-shifts.md): stationarity and ergodicity of the one-sided reference process.

## Sources

- László Györfi and Gusztáv Morvai, “Queueing for ergodic arrivals and services,” in *Limit Theorems in Probability and Statistics*, Vol. II, 2002, pp. 127–141, [open copy](https://arxiv.org/pdf/0709.2330), §2.1, Definition 1 (numbered p. 1).

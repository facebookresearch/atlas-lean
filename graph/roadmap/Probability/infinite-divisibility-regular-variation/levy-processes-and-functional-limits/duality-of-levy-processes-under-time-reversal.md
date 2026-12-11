# Duality of a Lévy process under time reversal

Reversing a real Lévy process from a fixed time $t$ gives a process with the same law on $[0, t]$; in particular $X_t - \underline{X}_t$ has the law of the supremum $\overline{X}_t$.

Let $X = (X_s)_{s \ge 0}$ be a real-valued [Lévy process](levy-process-definition.md), and write $\overline{X}_t = \sup_{0 \le s \le t} X_s$ and $\underline{X}_t = \inf_{0 \le s \le t} X_s$. Fix $t > 0$, and write $X_{u-}$ for the left limit of $X$ at $u > 0$, with the convention $X_{0-} = 0$. Then the process $\{X_t - X_{(t-s)-} : 0 \le s \le t\}$ has the same law as $\{X_s : 0 \le s \le t\}$. Consequently $X_t - \underline{X}_t$ has the same law as $\overline{X}_t$.

## Depends on

- [Lévy process and characteristic exponent](levy-process-definition.md)

## Proof depends on

- [Lévy process and characteristic exponent](levy-process-definition.md)

## Sources

- A. Kuznetsov, A. E. Kyprianou and V. Rivero, "The theory of scale functions for spectrally negative Lévy processes", arXiv:1104.1280v1 [math.PR], 2011, <https://arxiv.org/abs/1104.1280v1>, Section 2.1, paragraph "The Wiener–Hopf factorization", p. 14, which states the duality for a general Lévy process as "a direct consequence of stationary and independent increments and càdlàg paths", and its consequence for $X_t - \underline{X}_t$.

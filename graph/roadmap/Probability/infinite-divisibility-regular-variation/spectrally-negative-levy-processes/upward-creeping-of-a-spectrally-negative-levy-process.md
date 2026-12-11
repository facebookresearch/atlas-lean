# Upward creeping of a spectrally negative Lévy process

Let $X$ be a [spectrally negative Lévy process](spectrally-negative-levy-process.md), let $x < a$ and $\tau_a^+ = \inf\{t > 0 : X_t > a\}$. Then $P_x$-almost surely, $X_{\tau_a^+} = a$ on $\{\tau_a^+ < \infty\}$.

## Depends on

- [Spectrally negative Lévy process and its Laplace exponent](spectrally-negative-levy-process.md): $X$ and $P_x$.

## Proof depends on

- [Spectrally negative Lévy processes have no upward jumps](spectrally-negative-levy-processes-have-no-upward-jumps.md): on $\{\tau_a^+ < \infty\}$, right continuity of the paths gives $X_{\tau_a^+} \ge a$, and $X_{\tau_a^+ -} \le a$ by the definition of $\tau_a^+$ (as $x < a$); since $\Delta X_{\tau_a^+} \le 0$, $X_{\tau_a^+} \le X_{\tau_a^+ -} \le a$.

## Sources

- A. Kuznetsov, A. E. Kyprianou and V. Rivero, "The theory of scale functions for spectrally negative Lévy processes", arXiv:1104.1280v1 [math.PR], 2011, <https://arxiv.org/abs/1104.1280v1>, Section 2.1, paragraph "Creeping" (upward creeping over every level above the initial position), and the sketch proof of Theorem 2.6 (iii).

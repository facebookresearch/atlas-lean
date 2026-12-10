# Exit identities for an interval

Let $X$ be a [spectrally negative Lévy process](spectrally-negative-levy-process.md) with [$q$-scale functions](scale-function.md) $W^{(q)}$ and $Z^{(q)}(x) = 1 + q\int_0^x W^{(q)}(y)\, dy$, and let $\tau_a^+ = \inf\{t > 0 : X_t > a\}$ and $\tau_0^- = \inf\{t > 0 : X_t < 0\}$. For all $q \ge 0$, $a > 0$ and $x \le a$,

$$E_x\bigl[e^{-q\tau_a^+} \mathbf 1_{\{\tau_a^+ < \tau_0^-\}}\bigr] = \frac{W^{(q)}(x)}{W^{(q)}(a)} \quad (x < a), \qquad E_x\bigl[e^{-q\tau_0^-} \mathbf 1_{\{\tau_0^- < \tau_a^+\}}\bigr] = Z^{(q)}(x) - Z^{(q)}(a)\frac{W^{(q)}(x)}{W^{(q)}(a)}.$$

## Depends on

- [Spectrally negative Lévy process and its Laplace exponent](spectrally-negative-levy-process.md): the process and its laws $P_x$.
- [Scale functions of a spectrally negative Lévy process](scale-function.md): $W^{(q)}$ and $Z^{(q)}$.

## Proof depends on

- [Existence and uniqueness of scale functions](existence-and-uniqueness-of-scale-functions.md): the identities are stated for the scale functions whose existence it asserts.
- [Scale functions are nondecreasing and positive](scale-functions-are-nondecreasing-and-positive.md): $W^{(q)}(a) > 0$, so the quotients are defined.
- [One-sided downward exit identity](one-sided-downward-exit-identity.md): the transform of $\tau_0^-$ without the upper barrier, for $q > 0$.
- [Upward creeping of a spectrally negative Lévy process](upward-creeping-of-a-spectrally-negative-levy-process.md): $X_{\tau_a^+} = a$ on $\{\tau_a^+ < \infty\}$, so the strong Markov property at $\tau_a^+$ splits $E_x[e^{-q\tau_0^-}\mathbf 1_{\{\tau_0^- < \infty\}}]$ into the second left side plus $E_x[e^{-q\tau_a^+}\mathbf 1_{\{\tau_a^+ < \tau_0^-\}}]\,$ $E_a[e^{-q\tau_0^-}\mathbf 1_{\{\tau_0^- < \infty\}}]$; with the analogous identity for $\tau_a^+$ this gives both formulas for $q > 0$, and letting $q \downarrow 0$ gives $q = 0$.

## Sources

- A. Kuznetsov, A. E. Kyprianou and V. Rivero, "The theory of scale functions for spectrally negative Lévy processes", arXiv:1104.1280v1 [math.PR], 2011, <https://arxiv.org/abs/1104.1280v1>, Theorem 1.2, Corollary 2.2 and Theorem 2.6 (i) and (iii) with its sketch proof; the survey presents the identities as established results with references to the original work.

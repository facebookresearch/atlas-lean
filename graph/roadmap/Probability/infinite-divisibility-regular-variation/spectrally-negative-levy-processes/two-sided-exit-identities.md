# Exit identities for an interval

Let $X$ be a [spectrally negative Lévy process](spectrally-negative-levy-process.md) with [$q$-scale functions](scale-function.md) $W^{(q)}$ and $Z^{(q)}(x) = 1 + q\int_0^x W^{(q)}(y)\, dy$, and let $\tau_a^+ = \inf\{t > 0 : X_t > a\}$ and $\tau_0^- = \inf\{t > 0 : X_t < 0\}$. For all $q \ge 0$, $a > 0$ and $x \le a$,

$$E_x\bigl[e^{-q\tau_a^+} \mathbf 1_{\{\tau_a^+ < \tau_0^-\}}\bigr] = \frac{W^{(q)}(x)}{W^{(q)}(a)} \quad (x < a), \qquad E_x\bigl[e^{-q\tau_0^-} \mathbf 1_{\{\tau_0^- < \tau_a^+\}}\bigr] = Z^{(q)}(x) - Z^{(q)}(a)\frac{W^{(q)}(x)}{W^{(q)}(a)}.$$

## Depends on

- [Spectrally negative Lévy process and its Laplace exponent](spectrally-negative-levy-process.md): the process and its laws $P_x$.
- [Scale functions of a spectrally negative Lévy process](scale-function.md): $W^{(q)}$ and $Z^{(q)}$.

## Proof depends on

- [Existence and uniqueness of scale functions](existence-and-uniqueness-of-scale-functions.md): the identities are stated for the scale functions whose existence it asserts; when $\psi'(0+) > 0$ its existence proof gives $W(x) = P_x(\inf_{t \ge 0} X_t \ge 0)/\psi'(0+)$.
- [Scale functions are nondecreasing and positive](scale-functions-are-nondecreasing-and-positive.md): $W^{(q)}(a) > 0$, so the quotients are defined.
- [Upward creeping of a spectrally negative Lévy process](upward-creeping-of-a-spectrally-negative-levy-process.md): $X_{\tau_a^+} = a$ on $\{\tau_a^+ < \infty\}$. Let $q = 0$, $\psi'(0+) > 0$ and $0 \le x < a$. Then $X$ drifts to $+\infty$ (source, Section 1.1), so $\tau_a^+ < \infty$ almost surely, and a path that stays nonnegative has $\tau_0^- = \infty$. The strong Markov property at $\tau_a^+$ therefore gives $W(x) = P_x(\tau_a^+ < \tau_0^-)\,W(a)$, which is the first formula; for $x < 0$ both sides vanish.
- [Exponential change of measure for a spectrally negative Lévy process](exponential-change-of-measure.md): for $q > 0$, $E_x[e^{-q\tau_a^+}\mathbf 1_{\{\tau_a^+ < \tau_0^-\}}]$ $= e^{-\Phi(q)(a - x)}\,P^{\Phi(q)}_x(\tau_a^+ < \tau_0^-)$, and under $P^{\Phi(q)}$ the Laplace exponent has right derivative $\psi'(\Phi(q)) > 0$ at $0$, so the previous case applies.
- [The $q$-scale function under exponential tilting](q-scale-function-under-exponential-tilting.md): the scale function under $P^{\Phi(q)}$ is $W_{\Phi(q)}(x) = e^{-\Phi(q)x}W^{(q)}(x)$, which turns the previous line into the first formula for $q > 0$. For $q = 0$ and $\psi'(0+) \le 0$ the source lets $q \downarrow 0$, with monotone convergence on the left and the continuity of $W^{(q)}(x)$ in $q$ on the right.
- [One-sided downward exit identity](one-sided-downward-exit-identity.md): the transform of $\tau_0^-$ without the upper barrier, for $q > 0$. The strong Markov property at $\tau_a^+$ splits $E_x[e^{-q\tau_0^-}\mathbf 1_{\{\tau_0^- < \infty\}}]$ into the second left side plus $E_x[e^{-q\tau_a^+}\mathbf 1_{\{\tau_a^+ < \tau_0^-\}}]\,$ $E_a[e^{-q\tau_0^-}\mathbf 1_{\{\tau_0^- < \infty\}}]$; with the first formula this gives the second for $q > 0$ and $x < a$, and letting $q \downarrow 0$ in the same way gives $q = 0$. At $x = a$ both sides vanish, since $\tau_a^+ = 0$ almost surely (source, Section 2.1, on the regularity of the upper half-line).

## Sources

- A. Kuznetsov, A. E. Kyprianou and V. Rivero, "The theory of scale functions for spectrally negative Lévy processes", arXiv:1104.1280v1 [math.PR], 2011, <https://arxiv.org/abs/1104.1280v1>, Theorem 1.2 with its proof (after the proof of Theorem 2.1), Corollary 2.2 and Theorem 2.6 (i) and (iii) with its sketch proof; the survey presents the identities as established results with references to the original work.

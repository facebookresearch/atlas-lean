# Stopped scale-function martingale

Let $X$ be a [spectrally negative Lévy process](spectrally-negative-levy-process.md) with [$q$-scale function](scale-function.md) $W^{(q)}$ for some $q \ge 0$, let $a > 0$, and let $\tau = \tau_0^- \wedge \tau_a^+$ with $\tau_a^+ = \inf\{t > 0 : X_t > a\}$ and $\tau_0^- = \inf\{t > 0 : X_t < 0\}$. Then for every $x \in [0, a)$ the process $e^{-q(t \wedge \tau)} W^{(q)}(X_{t \wedge \tau})$, $t \ge 0$, is a $P_x$-martingale.

## Depends on

- [Spectrally negative Lévy process and its Laplace exponent](spectrally-negative-levy-process.md): $X$ and $P_x$.
- [Scale functions of a spectrally negative Lévy process](scale-function.md): $W^{(q)}$.

## Proof depends on

- [Exit identities for an interval](two-sided-exit-identities.md): $E_y[e^{-q\tau_a^+}\mathbf 1_{\{\tau_a^+ < \tau_0^-\}}]$ $= W^{(q)}(y)/W^{(q)}(a)$ for $y < a$.
- [Scale functions are nondecreasing and positive](scale-functions-are-nondecreasing-and-positive.md): $W^{(q)}(a) > 0$.
- [Upward creeping of a spectrally negative Lévy process](upward-creeping-of-a-spectrally-negative-levy-process.md): $X_{\tau} = a$ on $\{\tau_a^+ < \tau_0^-\}$.

By the strong Markov property at $t \wedge \tau$,

$$E_x[e^{-q\tau_a^+}\mathbf 1_{\{\tau_a^+ < \tau_0^-\}} \mid \mathcal F_{t \wedge \tau}] = e^{-q(t \wedge \tau)} W^{(q)}(X_{t \wedge \tau})/W^{(q)}(a),$$

using upward creeping on $\{\tau_a^+ < \tau_0^-\}$ and $W^{(q)}(X_{\tau}) = 0$ on $\{\tau_0^- < \tau_a^+\}$ (where $X_\tau < 0$, or $X_\tau = 0$ when $X$ creeps downward, which requires $\sigma > 0$ and then $W^{(q)}(0) = 0$); a conditional expectation of a fixed integrable variable is a martingale.

## Sources

- F. Avram, Z. Palmowski and M. R. Pistorius, "On the optimal dividend problem for a spectrally negative Lévy process", *Annals of Applied Probability* 17(1):156–180, 2007, <https://doi.org/10.1214/105051606000000709>, Section 3, martingale property (3.7) (printed p. 160).

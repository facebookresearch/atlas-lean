# Union bound on invalid observations with unequal budgets

Let $\iota$ index the observations and $\Omega$ be a sample space with a σ-algebra. For an index $i$
and an outcome $\omega$ let $r_i(\omega)$ be the resolution time, $b_i$ the settling budget,
$y_i(\omega)$ the ideal voltage, $e_i(\omega)$ the noise, $x_i(\omega)$ the observed voltage and
$\beta_i(\omega)$ the expected bit, and let $V_{ol} < V_{il} < V_{ih} < V_{oh}$ be real voltage
levels. Suppose the [settling guarantee](settling-guarantee.md) holds: $x_i = y_i + e_i$, and
whenever $r_i(\omega) \le b_i$ the ideal voltage encodes the expected bit ($y_i(\omega) \le V_{ol}$
for a false bit, $y_i(\omega) \ge V_{oh}$ for a true bit) and
$|e_i(\omega)| < \min(V_{il} - V_{ol}, V_{oh} - V_{ih})$. Let $\iota$ be finite and $\mu$ an arbitrary measure on $\Omega$ (interpreted as outer measure
when an event is not measurable; no measurability of [invalid events](invalid-event.md) is
assumed). Let $c \in \mathbb{R}$, $\tau > 0$, and $b_i \in \mathbb{R}$ for every $i$, and suppose
every [budget-expiry event](resolution-exceeds-event.md) has the tail bound
$\mu\{\omega : b_i < r_i(\omega)\} \le \max(c\, e^{-b_i/\tau}, 0)$ (in $[0, \infty]$, clamping
negative values to $0$). Then the measure of some invalid observation is at most the sum of the
clamped tail bounds:

$$\mu\Bigl(\bigcup_{i \in \iota} \{\omega : x_i(\omega) \text{ is invalid}\}\Bigr)
\le \sum_{i \in \iota} \max\bigl(c\, e^{-b_i/\tau}, 0\bigr).$$

No independence between the observations is assumed: this is the union bound applied to the
[bound for each index](measure-invalid-event-le-of-tail.md).

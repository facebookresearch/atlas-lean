# Stieltjes measure of a half-open interval

Let $R$ be a linearly ordered set with the order topology, densely ordered and second countable, in which closed bounded intervals are compact, with its Borel σ-algebra; for example $R = \mathbb R$ or $R = [0, \infty)$. Let $f \colon R \to \mathbb R$ be non-decreasing and right-continuous, with [Stieltjes measure](stieltjes-measure.md) $\mu_f$. Then for all $a, b \in R$,

$$\mu_f\bigl((a, b]\bigr) = \max\bigl(f(b) - f(a), 0\bigr),$$

which is $f(b) - f(a)$ when $a \le b$ and $0$, the measure of the empty interval, when $b < a$.

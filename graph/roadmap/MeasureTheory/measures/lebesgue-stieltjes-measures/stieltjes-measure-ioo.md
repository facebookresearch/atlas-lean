# Stieltjes measure of an open interval

Let $R$ be a linearly ordered set with the order topology, densely ordered and second countable, in which closed bounded intervals are compact, with its Borel σ-algebra; for example $R = \mathbb R$ or $R = [0, \infty)$. Let $f \colon R \to \mathbb R$ be non-decreasing and right-continuous, with [Stieltjes measure](stieltjes-measure.md) $\mu_f$. Then for all $a, b \in R$,

$$\mu_f\bigl((a, b)\bigr) = \max\bigl(f(b-) - f(a), 0\bigr),$$

where $f(b-)$ is the left limit of $f$ at $b$, the limit of $f(x)$ as $x \to b$ with $x < b$, and $f(b-) = f(b)$ when $b$ is the least element of $R$ or $f$ has no such limit.

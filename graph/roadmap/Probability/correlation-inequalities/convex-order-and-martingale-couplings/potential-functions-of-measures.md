# Potential functions of measures with finite first moment

For $\mu$ in the set $\mathcal M$ of the page on [convex order for finite measures](convex-order-of-finite-measures.md), with mass $k$ and, if $k > 0$, barycenter $m$, the *potential function* $u_\mu(x) = \int |y - x|\,d\mu(y)$ is convex and satisfies $u_\mu(x) - k|x - m| \to 0$ as $x \to \pm\infty$. Conversely, if $f : \mathbb R \to \mathbb R$ is convex and $f(x) - k|x - m| \to 0$ as $x \to \pm\infty$ for some $m \in \mathbb R$ and $k \ge 0$, there is exactly one $\mu \in \mathcal M$ with $f = u_\mu$, namely one half of the distributional second derivative of $f$.

## Depends on

- [Convex order and martingale transport plans for finite measures](convex-order-of-finite-measures.md)

## Proof depends on

- [Convex order and martingale transport plans for finite measures](convex-order-of-finite-measures.md)
- [Dominated convergence theorem for nonnegative functions](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/tendsto-lintegral-of-dominated-convergence.md)
- [Construction of measures on ℝ](../../foundations/probability-measures-from-distribution-functions/stieltjes-measure-construction.md)

## Proof

If $k = 0$ then $\mu = 0$ and $u_\mu = 0$. Let $k > 0$. Since $\int |y|\,d\mu(y) < \infty$, $u_\mu$ is finite, and it is convex as an integral of the convex functions $x \mapsto |y - x|$. For $x \ge m$, $k|x - m| = \int (x - y)\,d\mu(y)$, so

$$u_\mu(x) - k|x - m| = \int (|y - x| - (x - y))\,d\mu(y) = 2\int (y - x)^+\,d\mu(y),$$

which tends to $0$ as $x \to \infty$ by dominated convergence (for $x \ge 0$ the integrand is at most $|y|$). The limit at $-\infty$ is the same argument with $2\int (x - y)^+\,d\mu(y)$.

Conversely let $f$ be convex with $f(x) = k(x - m) + \varepsilon(x)$ for $x \to \infty$ and $f(x) = k(m - x) + \varepsilon(x)$ for $x \to -\infty$, where $\varepsilon \to 0$ at both ends. Its right derivative $f'_+$ is nondecreasing and right-continuous. For $x < z$, $f'_+(x) \le (f(z) - f(x))/(z - x)$, and letting $z \to \infty$ gives $f'_+ \le k$; for fixed $h > 0$,

$$f'_+(x) \ge (f(x) - f(x - h))/h = k + (\varepsilon(x) - \varepsilon(x - h))/h \to k$$

 as $x \to \infty$. So $f'_+(x) \to k$ as $x \to \infty$, and in the same way $f'_+(x) \to -k$ as $x \to -\infty$, with $-k \le f'_+ \le k$. If $k = 0$, then $f'_+ \equiv 0$, so $f$ is constant, the limits force the constant to be $0$, and $f = 0 = u_0$; so let $k > 0$. Let $\mu$ be half the Lebesgue–Stieltjes measure of $f'_+$, so $\mu(]-\infty, x]) = (f'_+(x) + k)/2$ and $\mu(\mathbb R) = k$. Its first moment is finite:

$$\int_{]0, \infty[} y\,d\mu(y) = \int_0^\infty \mu(]t, \infty[)\,dt = \frac12 \lim_{X \to \infty} \int_0^X (k - f'_+(t))\,dt = \frac12 \lim_{X \to \infty} (kX - f(X) + f(0)) = \frac12 (km + f(0)),$$

and similarly on $]-\infty, 0]$. So $\mu \in \mathcal M$. The right derivative of $u_\mu$ is $\mu(]-\infty, x]) - \mu(]x, \infty[) = 2\mu(]-\infty, x]) - k$, by dominated convergence applied to the difference quotients of $|y - x|$, which are bounded by $1$. Hence $f'_+ = (u_\mu)'_+$, and as convex functions are absolutely continuous on bounded intervals, $f - u_\mu$ is a constant $c$. By the first part, $u_\mu(x) - k|x - m'| \to 0$ at $\pm\infty$ for the barycenter $m'$ of $\mu$, so $k|x - m| - k|x - m'| \to c$ at both ends; this limit is $k(m' - m)$ at $+\infty$ and $k(m - m')$ at $-\infty$, so $c = 0$ and $f = u_\mu$. If also $f = u_\nu$ with $\nu \in \mathcal M$, the slopes at infinity give $\nu(\mathbb R) = k$, and the right derivatives give $2\nu(]-\infty, x]) - k = 2\mu(]-\infty, x]) - k$ for all $x$, so $\nu = \mu$. The identity $\mu(]a, b]) = \frac12 (f'_+(b) - f'_+(a))$ says that $\mu$ is half the distributional second derivative of $f$.

## Sources

- M. Beiglböck and N. Juillet, "On a problem of optimal transport under marginal martingale constraints", *The Annals of Probability* 44(1):42–106, 2016, <https://doi.org/10.1214/14-AOP966>: Section 4.1, the definition of potential functions and Proposition 4.1.
- F. Hirsch and B. Roynette, "A new proof of Kellerer's theorem", *ESAIM: Probability and Statistics* 16:48–60, 2012, <https://doi.org/10.1051/ps/2011164>: Section 2.1, Proposition 2.1 and its proof, for probability measures with finite first moment and the call function $C_\mu(x) = \int (y - x)^+\,d\mu(y)$, for which $2C_\mu(x) = u_\mu(x) - x + \int y\,d\mu(y)$; measures of mass $k > 0$ by normalization.

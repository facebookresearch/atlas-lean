# Hölder classes of exponent between one half and one satisfy Brown and Low's uniform smoothness condition

For $1/2 < \alpha < 1$, the functions on $[0, 1]$ with Hölder constant $B$ and exponent $\alpha$ are approximated by their step functions on the bins $[(i-1)/n, i/n)$, with values at the points $i/(n+1)$, uniformly well enough that $n$ times the squared $L^2$ error tends to zero.

Let $1/2 < \alpha < 1$ and $B > 0$, and let $\Theta^{(1)}_{\alpha, B}$ be the set of functions $f : [0, 1] \to \mathbb{R}$ with

$$
|f(x + \Delta) - f(x)| \le B|\Delta|^\alpha \qquad \text{for all } x, x + \Delta \in [0, 1].
$$

For $f \in \Theta^{(1)}_{\alpha, B}$ and an integer $n \ge 1$, let $\bar f_n$ be the step function

$$
\bar f_n(t) = f\!\left(\frac{i}{n+1}\right) \quad \text{for } \frac{i-1}{n} \le t < \frac{i}{n},\ i = 1, \dots, n, \qquad \bar f_n(1) = f\!\left(\frac{n}{n+1}\right).
$$

Then for every $n \ge 1$ and every $f \in \Theta^{(1)}_{\alpha, B}$,

$$
n \int_0^1 \bigl(f(t) - \bar f_n(t)\bigr)^2\,dt \le \frac{n^2 B^2}{2\alpha + 1} \left(\frac{1}{n}\right)^{2\alpha + 1},
$$

and the right side tends to $0$ as $n \to \infty$, since $2\alpha + 1 > 2$. Hence

$$
\lim_{n \to \infty} \sup_{f \in \Theta^{(1)}_{\alpha, B}} n \int_0^1 \bigl(f(t) - \bar f_n(t)\bigr)^2\,dt = 0.
$$

The page assumes $\alpha < 1$.

## Depends on

None.

## Proof depends on

None.

## Sources

- L. D. Brown and M. G. Low, "Asymptotic equivalence of nonparametric regression and white noise", *Annals of Statistics* 24(6) (1996), 2384–2398, Example 1.1, (1.4), p. 2386, and the verification of (4.5) after Remark 4.1, p. 2390, [DOI:10.1214/aos/1032181159](https://doi.org/10.1214/aos/1032181159).

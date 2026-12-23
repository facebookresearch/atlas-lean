# Hyperbolicity of Jensen polynomials from a log-ratio expansion

Let $\alpha$ and $\delta$ be sequences of positive real numbers with $\delta(n) \to 0$, let $A$ be any real sequence, and let $d \in \mathbb{N}$ (the source assumes $A > 0$ and $d \ge 1$; the general case without those two assumptions is derived here), and for $3 \le j \le d$ let $g_j$ be a real
sequence with $g_j(n) = o(\delta(n)^j)$ as $n \to \infty$. Suppose that for every natural number
$k \le d$,

$$
\log \frac{\alpha(n + k)}{\alpha(n)} = A(n) k - \delta(n)^2 k^2 + \sum_{j=3}^{d} g_j(n) k^j +
o(\delta(n)^d)
$$

as $n \to \infty$. Then for all sufficiently large $n$ the Jensen polynomial
$J_\alpha^{d,n}(X) = \sum_{j=0}^{d} \binom{d}{j} \alpha(n + j) X^j$ is hyperbolic: the number of
its real roots, counted with multiplicity, equals its degree.

The source also proves that suitably renormalized Jensen polynomials converge to the Hermite
polynomials.

## Sources

- Jashan Bal, Fern Haraldson, Joshua Males and Ian Thompson, *Jensen Polynomials Associated with Wright's Circle Method: Hyperbolicity and Turán Inequalities*, INTEGERS 25 (2025), Article A36, Theorem 5, quoted there from Griffin, Ono, Rolen and Zagier.

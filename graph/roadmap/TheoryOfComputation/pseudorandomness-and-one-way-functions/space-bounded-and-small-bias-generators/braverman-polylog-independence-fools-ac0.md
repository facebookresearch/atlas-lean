# Braverman's theorem: polylogarithmic independence fools AC⁰

Braverman proved the Linial–Nisan conjecture: every distribution that is polylogarithmically-wise independent fools all small constant-depth circuits.

**Theorem (Braverman, 2010).** There is a constant $c$ such that for all $m, d \ge 1$ and $0 < \varepsilon < 1$, with $r = \lceil (\log_2(m/\varepsilon))^{c d^2} \rceil$ where a distribution $\mu$ on $\{0,1\}^n$ is $r$-wise independent if its projection to every set of at most $\min(r, n)$ coordinates is uniform (so for $r \ge n$ it is uniform and the statement is trivial): if $\mu$ is an $r$-wise independent distribution on $\{0,1\}^n$ and $F$ is computed by a circuit of size $m$ and depth $d$ with unbounded fan-in $\wedge, \vee$ gates and negations at the inputs, then $|\Pr_{x \sim \mu}[F(x) = 1] - \Pr_{x \sim U_n}[F(x) = 1]| \le \varepsilon$.

## Expansion

It suffices to find a real polynomial $f$ of degree $r$ that approximates $F$ in two senses: $\mathbb{E}_U|F - f|$ small (from Linial–Mansour–Nisan Fourier concentration) and $f = F$ outside a set of small measure under both $U$ and $\mu$ (from Razborov–Smolensky style low-degree approximation over $\mathbb{R}$, via Beigel–Reingold–Spielman probabilistic polynomials). Braverman combines the two into a single polynomial that is a one-sided sandwich up to a small error term, whose expectation is the same under $\mu$ and $U$ by $r$-wise independence.

Key unstated prerequisites needed before this node is ready for formalization:

- Linial–Mansour–Nisan concentration of the Fourier spectrum of constant-depth circuits on low degrees.
- Low-degree probabilistic real polynomials for constant-depth circuits that agree with the circuit except on a small set.

## Depends on

- [Linial-Mansour-Nisan: constant-depth circuits are learnable from quasi-polynomially many uniform examples](../../circuit-complexity/learning-under-the-uniform-distribution/lmn-learning-constant-depth-circuits.md)

## Proof depends on

- [Linial-Mansour-Nisan: constant-depth circuits are learnable from quasi-polynomially many uniform examples](../../circuit-complexity/learning-under-the-uniform-distribution/lmn-learning-constant-depth-circuits.md)

## Sources

- M. Braverman, "Polylogarithmic independence fools AC^0 circuits", Journal of the ACM 57(5) (2010), Article 28, [doi:10.1145/1754399.1754401](https://doi.org/10.1145/1754399.1754401) (main theorem, stated in the abstract and Section 1).

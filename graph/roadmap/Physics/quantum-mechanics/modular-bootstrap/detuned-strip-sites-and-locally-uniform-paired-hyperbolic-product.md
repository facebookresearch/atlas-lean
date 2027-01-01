# Detuned strip sites and locally uniform paired hyperbolic product

Let $c\ge 40$, $c'=c-1$ and $x_*=\operatorname{arsinh}(1)/\pi$. For $x\ge x_*$ define

$$
N(x)=\frac{2}{3\pi}\int_{x_*}^x \operatorname{arcosh}(\sinh(\pi u))\,du.
$$

For every integer $n\ge 1$ there is exactly one $\chi_n>x_*$ with
$c'N(\chi_n)=n-1/4$. These sites increase to infinity and satisfy

$$
0 < \chi_{n+1}-\chi_n < \frac32,\qquad
0 < \epsilon_n=\frac{\chi_{n+1}-\chi_n}{4} < \frac38.
$$

For complex $b,\zeta$ put

$$
T_\zeta(b)=\tanh\!\left(\frac{\pi(b-\zeta)}2\right)
           \tanh\!\left(\frac{\pi(b+\zeta)}2\right)
$$

where both factors are defined. Omit the first site, retain the second on the real axis and
pair the two displacements of each later site:

$$
P_n(b)=T_{\chi_n+i\epsilon_n}(b)T_{\chi_n-i\epsilon_n}(b)\quad(n\ge 3),
\qquad B(b)=T_{\chi_2}(b)\prod_{n=3}^\infty P_n(b).
$$

The product converges absolutely in these pairs and locally uniformly on
$|\operatorname{Im} b| < 5/8$. More precisely, for every nonempty compact subset $K$ of
that strip,

$$
\sum_{n=3}^\infty\sup_{b\in K}|P_n(b)-1| < \infty.
$$

The function $B$ is holomorphic and even there, is real on the real axis and satisfies
$|B(b)|\le 1$ for $|\operatorname{Im} b|\le 1/2$. Every partial product through a complete
pair, as well as $T_{\chi_2}$ alone, has modulus one on both lines
$\operatorname{Im} b=\pm 1/2$.

## Depends on

- [The slit-strip extremal potential and zero law](strip-potential-and-zero-law.md) for the site count $N$
- [Real inverse hyperbolic sine](../../../Analysis/special-functions/elementary-transcendental-functions/inverse-hyperbolic-functions/arsinh.md) and [the real inverse hyperbolic cosine on the positive branch](../../../Analysis/special-functions/elementary-transcendental-functions/inverse-hyperbolic-functions/hyperbolic-sine-of-the-inverse-hyperbolic-cosine.md)
- [Complex hyperbolic tangent](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-hyperbolic-tangent.md)
- [Convergence of finite partial products](../../../Topology/infinite-sums/infinite-products-along-a-summation-filter/convergence-of-finite-partial-products.md)
- [Holomorphic function](../../../Analysis/complex-analysis/cauchy-theory/cauchy-riemann-equations/holomorphic-function.md)

## Proof depends on

- [Intermediate value theorem](../../../Analysis/real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md)
- [Complex exponential in real coordinates](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-in-real-coordinates.md)
- [A summable majorant for the deviations of factors](../../../Analysis/sequences-and-series/convergence/uniform-convergence/local-uniform-convergence-of-products-near-one/a-summable-majorant-for-the-deviations-of-factor.md)
- [Convergence along natural initial intervals](../../../Topology/infinite-sums/initial-products-of-an-unconditional-product/convergence-along-natural-initial-intervals.md)
- [Locally uniform limits of holomorphic functions are holomorphic](../../../Analysis/complex-analysis/cauchy-theory/locally-uniform-limit-of-holomorphic.md)

## Sources

The spacing, convergence and strip estimates are derived here.

- ATLAS, *The slit-strip extremal potential and zero law*, for the site count only (not read; unverified).

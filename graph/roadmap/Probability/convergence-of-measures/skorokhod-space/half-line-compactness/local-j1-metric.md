# Skorokhod J1 metric on the half-line

Let $(E,r)$ be a metric space. Let $D_E[0,\infty)$ consist of paths $x:[0,\infty)\to E$ which are right-continuous and have a left limit at every positive time. Put $q(a,b)=\min(r(a,b),1)$. For a strictly increasing homeomorphism $\lambda$ of the half-line with $\lambda(0)=0$, set

$$
\gamma(\lambda)=\sup_{0\le s<t<\infty}\left|\log\frac{\lambda(t)-\lambda(s)}{t-s}\right|.
$$

Let $\Lambda$ be the set of these homeomorphisms with $\gamma(\lambda)<\infty$. For $x,y\in D_E[0,\infty)$ the Ethier–Kurtz metric is

$$
d(x,y)=\inf_{\lambda\in\Lambda}\max\left\{\gamma(\lambda),
\int_0^\infty e^{-u}\sup_{t\ge0}q\bigl(x(t\wedge u),y(\lambda(t)\wedge u)\bigr)\,du\right\}.
$$

Here $a\wedge b$ denotes the minimum, and the integral is with respect to real Lebesgue measure. The local Skorokhod $J_1$ topology is the topology induced by $d$.

## Depends on

- [Real logarithm](../../../../Analysis/special-functions/elementary-transcendental-functions/real-logarithm/log.md)
- [Lebesgue measure on the real line](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

None.

## Sources

- S. N. Ethier and T. G. Kurtz, [*Markov Processes: Characterization and Convergence*](https://doi.org/10.1002/9780470316658), Wiley (1986; 2005 reprint), Chapter 3, §5, equations (5.1)–(5.3) and the metric definition, pp. 116–118.

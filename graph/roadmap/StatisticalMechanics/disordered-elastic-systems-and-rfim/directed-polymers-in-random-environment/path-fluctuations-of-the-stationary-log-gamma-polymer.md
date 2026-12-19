# Path fluctuations of the stationary log-gamma polymer

Along the characteristic direction, the path of the log-gamma polymer with stationary boundary weights fluctuates on the exact scale $N^{2/3}$ around the diagonal of its rectangle: the wandering exponent is $2/3$.

Let $0 < \theta < \mu$ and take the [log-gamma polymer with stationary boundary weights](log-gamma-polymer-with-boundary-weights.md), with quenched polymer measures $Q^\omega_{m,n}$ on the up-right paths $x = (x_k)_{0 \le k \le m+n}$ from $(0,0)$ to $(m,n)$, and annealed measure $P = P_{m,n} = \mathbb{E}\, Q^\omega_{m,n}$. Let $\Psi_1$ be the trigamma function. Fix $\gamma > 0$, and for a scaling parameter $N \ge 1$ let $(m, n)$ satisfy

$$
|m - N \Psi_1(\mu - \theta)| \le \gamma N^{2/3} \qquad\text{and}\qquad |n - N \Psi_1(\theta)| \le \gamma N^{2/3} .
$$

For $0 \le j \le n$ let $v_0(j)$ and $v_1(j)$ be the leftmost and rightmost points of the path on the horizontal line at height $j$: the least and the largest $i$ with $x_k = (i, j)$ for some $k$.

**Theorem (Seppäläinen, 2012).**

1. Let $0 \le \tau < 1$. There are constants $C_1, C_2 < \infty$ such that for all $N \ge 1$ and $b \ge C_1$,

    $$
    P\Big( v_0(\lfloor \tau n \rfloor) < \tau m - b N^{2/3} \ \text{ or } \ v_1(\lfloor \tau n \rfloor) > \tau m + b N^{2/3} \Big) \;\le\; C_2\, b^{-3},
    $$

    and the same bound holds for the leftmost and rightmost points on vertical lines, with the roles of the two coordinates exchanged.
2. Let $0 < \tau < 1$. For every $\varepsilon > 0$ there is $\delta > 0$ such that

    $$
    \limsup_{N \to \infty} P\big( |x_k - (\tau m, \tau n)| \le \delta N^{2/3} \text{ for some } k \big) \;\le\; \varepsilon .
    $$

The constants depend on $\theta$, $\mu$, $\gamma$ and $\tau$, and for parameters in a compact set they can be taken the same. Part 1 bounds the transversal fluctuations by $N^{2/3}$, and part 2 shows that, with probability at least $1 - \varepsilon$ for large $N$, the path does not come within a small multiple of $N^{2/3}$ of a given point of the diagonal, so the scale $N^{2/3}$ is exact. The published proof of part 2 rests on a step that the author's corrected version (arXiv:0911.2446v4, Introduction and Lemma 5.4) and the erratum (p. 2056) correct. In its terms this proves the conjectured value $\zeta = 2/3$ for the path fluctuations of the model with boundary; with $\chi = 1/3$ from the [free-energy variance](free-energy-variance-of-the-stationary-log-gamma-polymer.md), the exponents satisfy $\chi = 2\zeta - 1$.

## Depends on

- [Log-gamma directed polymer with stationary boundary weights](log-gamma-polymer-with-boundary-weights.md): the weights and the polymer measures

## Proof depends on

- [Burke property of the log-gamma polymer](burke-property-of-the-log-gamma-polymer.md): the polymer in a subrectangle again has stationary boundary weights
- [Exit-point bounds for the stationary log-gamma polymer](exit-point-bounds-for-the-stationary-log-gamma-polymer.md): the annealed exit-point tails (part 1) and the absence of short exits (part 2), applied in subrectangles

## Sources

- T. Seppäläinen, "Scaling for a one-dimensional directed polymer with boundary conditions", *The Annals of Probability* 40 (2012), 19–73, §2, (2.9)–(2.12) and Theorem 2.3, proved in §6 from Corollary 4.4 and Proposition 5.3; numbering as in the author's corrected version [arXiv:0911.2446v4](https://arxiv.org/abs/0911.2446v4), [doi:10.1214/10-AOP617](https://doi.org/10.1214/10-AOP617).
- T. Seppäläinen, "Erratum to 'Scaling for a one-dimensional directed polymer with boundary conditions'", *The Annals of Probability* 45 (2017), 2056–2058, [doi:10.1214/16-AOP1096](https://doi.org/10.1214/16-AOP1096).

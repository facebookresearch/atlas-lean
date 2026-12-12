# Decay and recovery of a product supplied at a constant rate

A product supplied at the constant rate $q$ and changing at the rate $\lambda$ recovers toward $q/\lambda$ after part of it is removed, while the removed part [decays as $e^{-\lambda t}$](../../../EarthScience/geochronology-and-stratigraphy/radioactive-decay-and-half-life/README.md); the fractions regained and lost over any interval are equal, and from equilibrium the total activity stays $q$.

Let $q \ge 0$, $\lambda > 0$, $a \ge 0$ and $r \ge 0$, and write $N_\infty = q / \lambda$. A [parent](../../../EarthScience/geochronology-and-stratigraphy/two-step-decay-chain/README.md) changes so slowly over the times considered that it supplies a product at the constant rate $q$; the product changes at the rate $\lambda$. At time $0$ an amount $a$ of product is taken away from the parent and an amount $r$ stays with it. The removed amount $N_s$ and the amount $N_r$ with the parent satisfy

$$N_s' = -\lambda N_s, \quad N_s(0) = a, \qquad N_r' = q - \lambda N_r, \quad N_r(0) = r,$$

and their activities are $\lambda N_s$ and $\lambda N_r$.

1. The unique differentiable solutions on $\mathbb{R}$ are $N_s(t) = a\, e^{-\lambda t}$ and $N_r(t) = N_\infty + (r - N_\infty)\, e^{-\lambda t}$.
2. For all $t_1 \le t_2$, $a\,\big(N_r(t_2) - N_r(t_1)\big) = (N_\infty - r)\,\big(N_s(t_1) - N_s(t_2)\big)$. If $a > 0$ and $r < N_\infty$, the fraction of the deficit $N_\infty - r$ regained by the parent over $[t_1, t_2]$ and the fraction of $a$ lost by the removed product over the same interval are both $e^{-\lambda t_1} - e^{-\lambda t_2}$; in particular both reach one half from $t = 0$ at the half-life $\log 2/\lambda$.
3. If the parent held the equilibrium amount before the removal, $a + r = N_\infty$, then $N_s(t) + N_r(t) = N_\infty$ and $\lambda N_s(t) + \lambda N_r(t) = q$ for all $t$: the activity taken away reappears in the parent exactly as fast as it disappears from the removed product.

## Sources

- E. Rutherford and F. Soddy, "The cause and nature of radioactivity. Part I", *Philosophical Magazine*, Series 6, 4 (1902), 370–396, Section IV, pp. 379–382, Eqs. (1) and (2): decay and recovery curves and the two assumptions of constant supply and geometric decay. [doi:10.1080/14786440209462856](https://doi.org/10.1080/14786440209462856)
- E. Rutherford and F. Soddy, "Radioactive change", *Philosophical Magazine*, Series 6, 5 (1903), 576–591, Section 5, "The conservation of radioactivity", pp. 581–583. [doi:10.1080/14786440309462960](https://doi.org/10.1080/14786440309462960)
- E. Rutherford, "A radio-active substance emitted from thorium compounds", *Philosophical Magazine*, Series 5, 49 (1900), 1–14: geometric decay of the emanation's activity and its rise to a constant value under steady supply. [doi:10.1080/14786440009463821](https://doi.org/10.1080/14786440009463821)

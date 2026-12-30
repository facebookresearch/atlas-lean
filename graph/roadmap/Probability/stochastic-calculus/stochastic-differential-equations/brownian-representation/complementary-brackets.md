# Complementary brackets on the positive and zero sets

Let $M$ be a real continuous local martingale starting at zero for a filtration $(\mathcal F_t)$ satisfying the usual conditions. Let $q\ge 0$ be real and progressively measurable, with $\langle M\rangle_t=\int_0^t q_s\,ds$ almost surely for all $t\ge 0$. Take the product with an independent standard Brownian motion $B$ and use the usual augmentation of $(\mathcal F_t\otimes\sigma(B_s:0\le s\le t))$.

In this filtration $M$ remains a continuous local martingale with the same bracket, $B$ remains a Brownian motion and $\langle M,B\rangle=0$. Set

$$
H_s=\begin{cases}1/\sqrt{q_s}&q_s>0,\\0&q_s=0,\end{cases}
\qquad J_s=\mathbf 1_{\{q_s=0\}}.
$$

These processes are progressive and stochastically integrable against $M$ and $B$, respectively. The continuous local martingales $U_t=\int_0^t H_s\,dM_s$ and $V_t=\int_0^t J_s\,dB_s$ satisfy, almost surely for every $t\ge 0$,

$$
\begin{aligned}
\langle U\rangle_t&=\int_0^t H_s^2\,d\langle M\rangle_s=\int_0^t\mathbf 1_{\{q_s>0\}}\,ds,\\
\langle V\rangle_t&=\int_0^t J_s^2\,ds=\int_0^t\mathbf 1_{\{q_s=0\}}\,ds,\\
\langle U,V\rangle_t&=0,\qquad \langle U+V\rangle_t=t.
\end{aligned}
$$

## Depends on

- [Local martingales and localization](../../../martingales/quadratic-variation-of-continuous-local-martingales/local-martingales-and-localization.md)
- [Quadratic variation and covariation](../../../martingales/quadratic-variation-of-continuous-local-martingales/quadratic-variation-process-m-for-continuous-loc.md)
- [Stochastic integral against a continuous local martingale](../../it-integral/stochastic-integral-against-continuous-local-mar.md)
- [Brownian motion with respect to a filtration](../../construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md)
- [Filtrations and progressive processes](../../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Usual augmentation and preservation of martingales](../../../martingales/stopping-times-and-martingale-problems/martingales-and-martingale-problems-are-preserve.md)

## Proof depends on

- [Monotone class theorem for product σ-algebras](../../../../MeasureTheory/measurable-spaces/monotone-class-theorem/generate-monotone-class-finite-unions-me.md)
- [Product integral as an iterated integral](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/product-integral-as-an-iterated-integral.md)
- [Lévy's characterization of Brownian motion](../../construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/levy-characterization-of-brownian-motion.md)
- [Bracket of Brownian motion](../../../martingales/quadratic-variation-of-continuous-local-martingales/bracket-integrability-on-a-finite-horizon.md)
- [Covariation of stochastic integrals](covariation-of-integrals.md)

## Sources

- P. J. C. Spreij, [*Stochastic integration*](https://staff.fnwi.uva.nl/p.j.c.spreij/onderwijs/master/si.pdf), University of Amsterdam lecture notes, May 17, 2024, §8.1, proof of Proposition 8.1, pp. 60–61 (product filtration, admissibility, orthogonality and the two terms of the bracket), and §6.3, Definition 6.15 and Theorem 6.16, p. 45 (integrability criterion and bracket formula). The usual conditions are the convention at the start of §8.

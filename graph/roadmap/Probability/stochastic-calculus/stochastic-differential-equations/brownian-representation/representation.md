# Brownian representation from a bracket density

Let $M$ be a real continuous local martingale starting at zero for a filtration $(\mathcal F_t)$ satisfying the usual conditions. Suppose that $q$ is a progressively measurable $[0,\infty)$-valued process and almost surely

$$
\langle M\rangle_t=\int_0^t q_s\,ds\qquad(t\ge 0).
$$

Take the product with a probability space carrying an independent standard Brownian motion $B$. Use the usual augmentation of $(\mathcal F_t\otimes\sigma(B_s:0\le s\le t))$. Put $h(0)=0$ and $h(r)=1/\sqrt r$ for $r>0$.

Then the process

$$
W_t=\int_0^t h(q_s)\,dM_s+\int_0^t\mathbf 1_{\{q_s=0\}}\,dB_s
$$

is a standard Brownian motion for this filtration. The process $\sqrt q$ is stochastically integrable against $W$, and almost surely for all $t\ge 0$,

$$
\int_0^t\sqrt{q_s}\,dW_s=\int_0^t\mathbf 1_{\{q_s>0\}}\,dM_s=M_t.
$$

The omitted integral $R_t=\int_0^t\mathbf 1_{\{q_s=0\}}\,dM_s$ has bracket

$$
\langle R\rangle_t=\int_0^t\mathbf 1_{\{q_s=0\}}\,d\langle M\rangle_s=0
$$

almost surely for all $t\ge 0$.

## Depends on

- [Local martingales and localization](../../../martingales/quadratic-variation-of-continuous-local-martingales/local-martingales-and-localization.md)
- [Quadratic variation of continuous local martingales](../../../martingales/quadratic-variation-of-continuous-local-martingales/quadratic-variation-process-m-for-continuous-loc.md)
- [Stochastic integral against a continuous local martingale](../../it-integral/stochastic-integral-against-continuous-local-mar.md)
- [Brownian motion with respect to a filtration](../../construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md)
- [Filtrations and progressive processes](../../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Usual augmentation](../../../martingales/stopping-times-and-martingale-problems/martingales-and-martingale-problems-are-preserve.md)

## Proof depends on

- [Existence of Brownian motion](../../construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/exists-is-brownian-real.md)
- [Complementary brackets on the positive and zero sets](complementary-brackets.md)
- [Lévy's characterization of Brownian motion](../../construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/levy-characterization-of-brownian-motion.md)
- [Covariation of stochastic integrals](covariation-of-integrals.md)
- [A continuous local martingale with zero bracket](zero-bracket.md)

## Sources

- P. J. C. Spreij, [*Stochastic integration*](https://staff.fnwi.uva.nl/p.j.c.spreij/onderwijs/master/si.pdf), University of Amsterdam lecture notes, May 17, 2024, §8.1, Proposition 8.1 and its proof, pp. 60–61, especially the product construction and the zero-bracket remainder. Here $q$ is the progressive density denoted by $X$ there. The product filtration is taken with the usual conditions stipulated at the start of §8.

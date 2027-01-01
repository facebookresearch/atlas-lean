# Knight's theorem on orthogonal continuous local martingales

Orthogonal continuous local martingales that start at zero and have infinite brackets become independent Brownian motions after separate time changes.

**Theorem (Knight).** Let $M^1,\dots,M^d$ be continuous local martingales on a filtered probability space satisfying the usual conditions, with $M^i_0=0$, $\langle M^i,M^j\rangle=0$ for $i\ne j$, and $\langle M^i\rangle_\infty=\infty$ almost surely for each $i$. Let $T^i_s=\inf\{t:\langle M^i\rangle_t>s\}$ and $\beta^i_s=M^i_{T^i_s}$. Then $\beta^1,\dots,\beta^d$ are independent standard Brownian motions.

## Expansion

Each beta^i is a Brownian motion by the Dambis-Dubins-Schwarz theorem. To prove independence, compute the joint characteristic functional of finitely many increments by writing $\exp\bigl(i\sum_j\int h_j\,d\beta^j+\tfrac12\sum_j\int h_j(s)^2\,ds\bigr)$, for step functions $h_j$, as a product of stochastic exponentials of the M^j in their own clocks. Orthogonality of the M^j makes the product a local martingale, and boundedness gives that its expectation is one, so that $\mathbb E\exp\bigl(i\sum_j\int h_j\,d\beta^j\bigr)=\exp\bigl(-\tfrac12\sum_j\int h_j(s)^2\,ds\bigr)$, which identifies the joint law as that of independent Brownian motions.

## Depends on

- [Quadratic variation of continuous local martingales](../../quadratic-variation-of-continuous-local-martingales/quadratic-variation-process-m-for-continuous-loc.md)
- [Kunita–Watanabe inequality for continuous local martingales](../../../stochastic-calculus/stochastic-differential-equations/continuous-semimartingales-bdg-and-girsanov/kunita-watanabe-inequality.md)

## Proof depends on

- [Lévy's characterization of multidimensional Brownian motion](../../../stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/levy-characterization-of-brownian-motion.md)
- [Doléans–Dade stochastic exponential of a continuous local martingale](../../../stochastic-calculus/stochastic-differential-equations/continuous-semimartingales-bdg-and-girsanov/doleans-dade-stochastic-exponential.md)
- [Dambis-Dubins-Schwarz theorem](dambis-dubins-schwarz-theorem.md)

## Sources

- F. B. Knight, A reduction of continuous square-integrable martingales to Brownian motion, Martingales, Lecture Notes in Mathematics 190, Springer (1971), 19-31, <https://doi.org/10.1007/BFb0065888>.
- D. Revuz and M. Yor, Continuous Martingales and Brownian Motion, 3rd ed., Springer (1999), Chapter V, Theorem 1.9, <https://doi.org/10.1007/978-3-662-06400-9>.

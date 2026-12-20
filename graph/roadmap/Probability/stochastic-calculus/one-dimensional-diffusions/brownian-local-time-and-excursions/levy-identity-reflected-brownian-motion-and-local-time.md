# Lévy's identity for reflected Brownian motion and local time

For standard Brownian motion $(B_t)_{t \ge 0}$ with running maximum $S_t = \sup_{0 \le s \le t} B_s$, the pair $(S_t - B_t, S_t)_{t \ge 0}$ has the same law in $C([0, \infty), \mathbb{R}^2)$ as $(|B_t|, L_t^0)_{t \ge 0}$.

Let $(B_t)_{t \ge 0}$ be a standard real Brownian motion with $B_0 = 0$, define the running maximum $S_t = \sup_{0 \le s \le t} B_s$, and let $L_t^0$ be the Tanaka local time of $B$ at $0$. Then the two $\mathbb{R}^2$-valued continuous processes

$$
(S_t - B_t,\; S_t)_{t \ge 0} \qquad \text{and} \qquad (|B_t|,\; L_t^0)_{t \ge 0}
$$

have the same distribution on $C([0, \infty), \mathbb{R}^2)$. The proof applies Skorokhod's reflection lemma to Tanaka's formula $|B_t| = \beta_t + L_t^0$, where $\beta_t = \int_0^t \operatorname{sgn}(B_s)\, dB_s$ is a standard Brownian motion by Lévy's characterization, yielding $L_t^0 = \sup_{0 \le s \le t} (-\beta_s)$ almost surely.

## Depends on

- [Existence of Brownian motion](../../construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/exists-is-brownian-real.md)
- [Tanaka's formula for Brownian motion at a fixed level](../../it-s-formula/tanaka-formula-for-brownian-motion-at-a-fixed-le.md)
- [Reflection principle](../../markov-properties-and-paths-of-brownian-motion/strong-markov-property-and-reflection-principle/reflection-principle.md)

## Proof depends on

- [Existence of Brownian motion](../../construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/exists-is-brownian-real.md)
- [Tanaka's formula for Brownian motion at a fixed level](../../it-s-formula/tanaka-formula-for-brownian-motion-at-a-fixed-le.md)
- [Reflection principle](../../markov-properties-and-paths-of-brownian-motion/strong-markov-property-and-reflection-principle/reflection-principle.md)
- [Lévy's characterization of multidimensional Brownian motion](../../construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/levy-characterization-of-brownian-motion.md)

## Sources

- D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, 3rd ed., Grundlehren der mathematischen Wissenschaften 293, Springer (1999), [Springer](https://link.springer.com/book/10.1007/978-3-662-06400-9), Chapter VI, Section 2, Theorem 2.3 (p. 240).
- I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd ed., Graduate Texts in Mathematics 113, Springer (1991), [Springer](https://link.springer.com/book/10.1007/978-1-4612-0949-2), Chapter 3, Section 3.6, Theorem 3.6.17 (with local time scaled by $1/2$ relative to Tanaka's normalization here, giving $(|W|, 2L)$).

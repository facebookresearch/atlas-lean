# Discounted resolvents of a Feller process are supermartingales

Let $E$ be a compact metric space and $(T_t)_{t\ge0}$ a strongly continuous semigroup of positive unital contractions on $C(E)$. Let $X$ be a Markov process with the representing transition kernels of $(T_t)$ and its natural filtration $(\mathcal F_t)$. For $f\in C(E)$ with $f\ge0$ and $\lambda>0$, put

$$R_\lambda f=\int_0^\infty e^{-\lambda u}T_uf\,du,$$

where the integral converges in $C(E)$ with its supremum norm. Then $e^{-\lambda t}R_\lambda f(X_t)$ is a bounded supermartingale for $(\mathcal F_t)$. This holds for any initial law of $X$.

## Depends on

- [Positive operators on $C(E)$ are given by Markov kernels](exists-markov-kernel-of-positive-operato.md).
- [Filtrations and stopping times](../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md).

## Proof

Strong continuity and $\|T_u f\|_\infty\le\|f\|_\infty$ give the norm integral and $\|R_\lambda f\|_\infty\le\|f\|_\infty/\lambda$. For $t,s\ge0$, the Markov property applied to the continuous function $R_\lambda f$ gives

$$\mathbb E[e^{-\lambda(t+s)}R_\lambda f(X_{t+s})\mid\mathcal F_t]
=e^{-\lambda t}\int_s^\infty e^{-\lambda v}T_vf(X_t)\,dv\le e^{-\lambda t}R_\lambda f(X_t).$$

Here the middle term uses the semigroup law and the inequality uses $T_vf\ge0$.

## Sources

- Rui Dong, [*Feller Processes and Semigroups*](https://www.stat.berkeley.edu/~pitman/s205s03/lecture27.pdf), Berkeley Stat 205B, Lecture 27 (Spring 2003), Definition 27.10 and Lemma 27.11, p. 5.
- S. N. Ethier and T. G. Kurtz, [*Markov Processes: Characterization and Convergence*](https://doi.org/10.1002/9780470316658), Wiley (1986), Ch. 1, Proposition 2.1, equations (2.1)–(2.2) (the norm-convergent resolvent integral and its bound).

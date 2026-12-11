# Conditional expectation of the generator integral for a Feller process

Let $E$ be a compact metric space and $(T_u)_{u\ge 0}$ a Feller semigroup on the real continuous functions $C(E)$: a strongly continuous semigroup of positive contractions for the supremum norm with $T_u1=1$. Let $A$ be its generator. On a filtered probability space $(\Omega,\mathcal F,(\mathcal F_t),\mathbb P)$, let $X$ be an adapted $E$-valued process with càdlàg paths. Assume the Markov property with respect to **this filtration**: for every $h\in C(E)$ and $t,u\ge 0$,

$$\mathbb E[h(X_{t+u})\mid\mathcal F_t]=(T_u h)(X_t)\qquad\text{almost surely}.$$

For every $f$ in the domain $\mathcal D(A)$ and every $t,s\ge 0$,

$$\mathbb E\!\left[\int_t^{t+s}(Af)(X_r)\,dr\;\middle|\;\mathcal F_t\right]
=\int_0^s(T_u Af)(X_t)\,du\qquad\text{almost surely}.$$

Indeed, $Af\in C(E)$ is bounded, and $(r,\omega)\mapsto (Af)(X_r(\omega))$ is jointly measurable. The map $(u,x)\mapsto(T_u Af)(x)$ is continuous by continuity in the supremum norm and continuity in $x$. Thus the right side is $\mathcal F_t$-measurable, and both integrals are bounded in absolute value by $s\lVert Af\rVert_\infty$. For $B\in\mathcal F_t$, apply Fubini to the left integral tested against $\mathbf 1_B$, use the Markov property at each fixed $u=r-t$, and apply Fubini again. This gives equal integrals over $B$ without requiring a single exceptional null set valid for all $u$.

## Depends on

- [Strongly continuous semigroups and their generators](../../../Analysis/operator-theory/strongly-continuous-contraction-semigroups.md)
- [Conditional expectation given a σ-field](../../foundations/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)
- [Progressive measurability of observables of an adapted càdlàg process](progressive-measurability-of-cadlag-observables.md)

## Proof depends on

- [Fubini's theorem for iterated integrals](../../../MeasureTheory/integration/iterated-integrals/integral-integral-swap.md)
- [Uniqueness of the conditional expectation](../../foundations/conditional-expectation/conditional-expectation-given-a-sigma-field/ae-eq-cond-exp-of-forall-set-integral-eq.md)

## Sources

- S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley (1986), Chapter 4, §1, proof of Proposition 1.7 (conditioning the time integral in the generator martingale), <https://doi.org/10.1002/9780470316658>.

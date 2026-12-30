# Bounded-rate jump Markov process on a compact space by uniformization

Let $E$ be a compact metric space and $\mu$ a finite kernel on $E$ such that $x\mapsto\mu(x,\cdot)$ is weakly continuous and $\lambda=\sup_x\mu(x,E)<\infty$ ($\lambda=0$, the zero kernel, is allowed). Then:

- $Bf(x)=\int_E\bigl(f(y)-f(x)\bigr)\,\mu(x,dy)$ is a bounded operator on $C(E)$ with domain $D(B)=C(E)$, and $T_t=e^{tB}$ is a Feller semigroup on $C(E)$;
- put $\Lambda=1+\lambda>0$ and $K(x,\cdot)=\bigl(\mu(x,\cdot)+(\Lambda-\mu(x,E))\,\delta_x\bigr)/\Lambda$, a weakly continuous probability kernel (since $x\mapsto\mu(x,E)$ is continuous). Running $K$ on the jumps of a Poisson clock of rate $\Lambda$, as in [the uniformized pure-jump process](../construction-of-markov-chains/poissonized-markov-chain-semigroup.md), gives a càdlàg Markov process $X$ with $T_tf(x)=\mathbb E_xf(X_t)$, and for every $f\in C(E)$

$$f(X_t)-f(X_0)-\int_0^tBf(X_s)\,ds$$

is a martingale. Since $\Lambda(K-I)=B$, any choice $\Lambda>\lambda$ gives the same law; the strictly positive choice $\Lambda=1+\lambda$ avoids dividing by zero when $\mu=0$.

For $\mu=0$: $\Lambda=1$, $K(x,\cdot)=\delta_x$, $B=0$ and $X_t=X_0$ for all $t$. Parent-independent mutation, $\mu(x,\cdot)=\frac\theta2\nu$ for a probability measure $\nu$ and $\theta\ge0$, is a case of the theorem, with $\theta=0$ the zero-rate case.

## Depends on

- [Strongly continuous contraction semigroups, generators and cores](../../../Analysis/operator-theory/strongly-continuous-contraction-semigroups.md)
- [The exponential of a bounded operator and its uniformly continuous group](../../../Analysis/operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-extension-and-operator-convergence/exponential-of-a-bounded-operator-is-a-uniformly-continuous-group.md)
- [Semigroup and generator of a Markov chain on a Poisson clock](../construction-of-markov-chains/poissonized-markov-chain-semigroup.md)

## Proof depends on

- [Continuous maps on a compact space are bounded](../../../Topology/function-spaces/continuous-functions-on-compact-spaces/continuous-maps-on-a-compact-space-are-bounded.md)
- [Monotonicity of the integral of integrable functions](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-mono.md)
- [Integral of a constant](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-const.md)
- [The generator of an exponential semigroup](../../../Analysis/partial-differential-equations/parabolic-equations/weak-solutions-of-parabolic-equations/strongly-continuous-semigroups-and-mild-solution/has-generator-at-exp.md)
- [Exponential interarrivals give a Poisson process](../../point-processes/poisson-processes/is-poisson-process-count.md)
- [Markov chain construction theorem](../construction-of-markov-chains/markov-chain-construction.md)
- [Skorokhod space D([0,T],E) for a metric space E: J1 topology and embeddings](../../convergence-of-measures/skorokhod-space/skorokhod-space-d-0-t-e-for-a-metric-space-e-j1.md)
- [Feller processes solve the martingale problem of their generator](../martingale-problems/feller-markov-processes-solve-their-martingale-p.md)
- [Markov kernels are determined by integrals of continuous functions](kernel-ext-of-forall-integral-continuous.md)
- [Markov path measure with a prescribed initial law](path-measure-with-an-initial-law.md)

## Expansion

- Continuity of $Bf$ for $f\in C(E)$ and boundedness of $B$ in the supremum norm.
- Weak continuity of the probability kernel $K$ and its action as a positive unital contraction on $C(E)$.
- The identity $e^{tB}=e^{-\Lambda t}\sum_{k=0}^\infty (\Lambda t)^k K^k/k!$ and the positive unital contraction property of $T_t$ for $t\ge 0$.
- Càdlàg paths, the Markov property and the transition formula $\mathbb E_x f(X_t)=T_tf(x)$ for the chain on an independent Poisson clock, allowing self-transitions even on uncountable $E$.
- Independence of the law of $X$ from the choice of $\Lambda>\lambda$ for each fixed starting point.
- Constant paths for the zero kernel and the specialization to parent-independent mutation $\mu(x,\cdot)=\frac\theta2\nu$ for $\theta\ge 0$.

## Sources

- S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley (1986), <https://onlinelibrary.wiley.com/doi/book/10.1002/9780470316658>, Chapter 4 (jump processes with bounded generators).
- J. R. Norris, *Markov Chains*, Cambridge University Press (1997), <https://www.statslab.cam.ac.uk/~jrn10//Markov/> (uniformization).

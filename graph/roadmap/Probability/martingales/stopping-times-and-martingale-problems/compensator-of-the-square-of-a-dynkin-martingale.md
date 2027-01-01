# Compensator of the square of a Dynkin martingale

Let $E$ be a compact metric space, let $B$ be a bounded linear operator on $C(E)$ such that every $T_t=e^{tB}$, $t\ge0$, is given by a probability kernel, $T_tf(x)=\int_Ef(y)\,P_t(x,dy)$, and let $X$ be a càdlàg $E$-valued process adapted to a filtration $(\mathcal F_t)$ that is Markov with semigroup $(T_t)$ with respect to it: $\mathbb E[f(X_{s+t})\mid\mathcal F_s]=T_tf(X_s)$ almost surely for all $f\in C(E)$ and $s,t\ge0$. Then $(T_t)$ is a Feller semigroup on $C(E)$ whose generator is $B$, with domain $C(E)$, so by [the martingale problem of a Feller process](../../markov-chains/martingale-problems/feller-markov-processes-solve-their-martingale-p.md) the process

$$M^f_t=f(X_t)-f(X_0)-\int_0^tBf(X_s)\,ds$$

is an $(\mathcal F_t)$-martingale for every $f\in C(E)$. Put

$$\Gamma(f)=B(f^2)-2f\,Bf\in C(E).$$

Then for every $f\in C(E)$ the process

$$(M^f_t)^2-\int_0^t\Gamma(f)(X_s)\,ds$$

is an $(\mathcal F_t)$-martingale.

## Depends on

- [Feller processes solve the martingale problem of their generator](../../markov-chains/martingale-problems/feller-markov-processes-solve-their-martingale-p.md)
- [The exponential of a bounded operator and its uniformly continuous group](../../../Analysis/operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-extension-and-operator-convergence/exponential-of-a-bounded-operator-is-a-uniformly-continuous-group.md)
- [Strongly continuous contraction semigroups, generators and cores](../../../Analysis/operator-theory/strongly-continuous-contraction-semigroups.md)

## Proof depends on

- [Feller processes solve the martingale problem of their generator](../../markov-chains/martingale-problems/feller-markov-processes-solve-their-martingale-p.md)
- [The generator of an exponential semigroup](../../../Analysis/partial-differential-equations/parabolic-equations/weak-solutions-of-parabolic-equations/strongly-continuous-semigroups-and-mild-solution/has-generator-at-exp.md)

## Expansion

A good expansion checks the statement against Chapter 4 of the book cited below, with an exact proposition and page. It then gives pages to:

- the Feller property of $(e^{tB})$ when its operators are given by probability kernels, with generator $B$ on all of $C(E)$;
- the second-order expansion of the conditional second moment of an increment over a short time, uniformly in the state;
- the sum of these moments over a partition, which uses the conditional Cauchy–Schwarz inequality and conditional dominated convergence.

## Sources

The result is derived here. The following source is credited for the subject only.

- S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley, 1986, <https://doi.org/10.1002/9780470316658>, Chapter 4, Section 1, the martingales associated with a Markov process and its generator (not read; unverified).

# Stopped-cost comparison for Markov-chain drift

Let $(X_n)_{n\geq 0}$ be a discrete-time Markov chain on a countable state space, with transition matrix $P$ and $X_0=x$. Write $PV(y)=\sum_zP(y,z)V(z)$ for the possibly infinite expectation in one step. Let $V,f,g$ be finite nonnegative functions, and suppose

$$PV(y)+f(y)\leq V(y)+g(y)\quad\text{for every state }y.$$

For any stopping time $\tau$ of the natural filtration, including one that can be infinite,

$$\mathbb E_x\!\left[\sum_{n<\tau} f(X_n)\right]
\leq V(x)+\mathbb E_x\!\left[\sum_{n<\tau}g(X_n)\right].$$

The sums start at time zero. They are zero if $\tau=0$ and are interpreted as extended nonnegative sums if $\tau=\infty$. In particular, if $f=1$ and $g=b\mathbf 1_F$ with $b\geq0$, the first positive visit $\tau_F^+=\inf\{n\geq 1:X_n\in F\}$ satisfies

$$\mathbb E_x\tau_F^+\leq V(x)+b\mathbf 1_F(x).$$

## Depends on

- [Markov chain construction](../construction-of-markov-chains/markov-chain-construction.md)
- [Step Mean](step-mean.md)
- [Filtrations and stopping times](../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)

## Proof depends on

- [Monotone convergence for nonnegative integrals](../../../MeasureTheory/integration/monotone-convergence-theorem/lintegral-i-sup.md)

## Proof idea

Stop first at $\tau_k=\tau\wedge k\wedge\inf\{n\geq0: V(X_n)+f(X_n)+g(X_n)\geq k\}$, for positive integers $k$. At every step $n<\tau_k$, the current state is in the region where all three functions are bounded by $k$. The drift hypothesis also bounds $PV(X_n)$ there, so the next stopped value is integrable; the value at an immediate stop is the fixed $V(x)$. Multiply the conditional drift inequality at time $n$ by $\mathbf 1_{\{n<\tau_k\}}$ and sum for $0\leq n<k$. The expected increments of $V$ telescope to $\mathbb E_x[V(X_{\tau_k})]-V(x)$. Dropping the nonnegative terminal value gives the inequality at $\tau_k$. The truncations increase to $\tau$ because the functions are finite at every state; apply monotone convergence to the two nonnegative cost sums separately. For $\tau_F^+$, the only possible visit to $F$ before the stop is the initial state, and the sum of unit costs is $\tau_F^+$.

## Sources

- S. P. Meyn, *Representations and Foster–Lyapunov criteria for stability*, ECE 555, Fall 2008, [§3.2, Theorem 3.2 and (32), pp. 14–15](https://faculty.eng.ufl.edu/meyn/wp-content/uploads/sites/671/archive/spm_files/Courses/ECE555-2011/555media/Sept10-Representations.pdf#page=14). The first-visit estimate is the specialization to unit cost and $b\mathbf 1_F$.

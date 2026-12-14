# Additive drift theorem

Let $P$ be a matrix with nonnegative entries on a finite state
space, $A$ a set of states, $g : X \to \mathbb{R}$ nonnegative and $c > 0$, and suppose the
one-step mean of $g$ falls by at least $c$ outside $A$:

$$\sum_y P(x, y)\, g(y) \le g(x) - c \quad \text{for every } x \notin A.$$

Then, for every state $x$,

$$\mathrm{expectedHittingTime}\,P\,A\,x \le g(x)/c,$$

which for a stochastic matrix bounds the expected hitting time of $A$ from $x$.

## Sources

- J. P. Heredia, B. Trubenová, D. Sudholt and T. Paixão, *Selection limits to adaptive walks on correlated landscapes*, Genetics 205 (2017) 803–825 (Appendix C, Theorem 4: for a process $(X_t)$ on a bounded set of nonnegative reals with $E(T_0 \mid X_0) < \infty$, if $E(X_t - X_{t+1} \mid X_0, \dots, X_t;\ X_t > 0) \ge \delta_u$ then $E(T_0 \mid X_0) \le X_0/\delta_u$, where $T_0$ is the first hitting time of $0$; the paper attributes the theorem to He and Yao (2001) and states it in the form of Lehre and Witt (2013), Theorem 1); derived here: the form for a finite Markov chain, a set $A$ and a nonnegative potential $g$, without assuming the expectation finite.

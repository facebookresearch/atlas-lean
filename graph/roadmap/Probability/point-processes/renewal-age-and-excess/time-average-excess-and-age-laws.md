# Time-average laws of excess and age

Watch a renewal process for a long time and record how often the time until the next renewal exceeds $y$. Along almost every path that fraction converges to the equilibrium tail. The same holds for the age. When the second moment is finite, the long-run average excess equals the long-run average age, and both are $E X^2/(2EX)$.

## Setting and conventions

Let $X_1, X_2, \dots$ be iid inter-renewal times with common distribution function $F$. Assume:

- $P(X_1 > 0) = 1$, so that $F(0) = 0$;
- $0 < E X_1 < \infty$. The lower bound already follows from strict positivity. It is stated because $E X_1$ appears as a denominator.

Set $S_0 = 0$ and $S_n = X_1 + \dots + X_n$ for $n \ge 1$. Let $N(t) = \max\{n \ge 0 : S_n \le t\}$ count the renewals in $(0, t]$, for $t \ge 0$. This is an ordinary, undelayed renewal process. For $s \ge 0$ define:

- the **excess** (residual life) $Y(s) = S_{N(s)+1} - s$, which is strictly positive;
- the **age** $A(s) = s - S_{N(s)}$, which is nonnegative and vanishes only at renewal epochs.

On the $n$-th cycle $[S_{n-1}, S_n)$ these are $Y(s) = S_n - s$ and $A(s) = s - S_{n-1}$. Write $X$ for a generic inter-renewal time. Gallager writes the age as $Z(t)$. These conventions follow [Age and excess life of a renewal process](age-and-excess-life.md).

## Statement

**Theorem.** Assume the hypotheses above.

1. For every $y \ge 0$, almost surely,

$$
\lim_{t \to \infty} \frac{1}{t} \int_0^t 1\{Y(s) > y\}\, ds \;=\; \frac{1}{E X} \int_y^\infty \bigl(1 - F(u)\bigr)\, du,
$$

and the same almost-sure limit holds with $Y$ replaced by the age $A$.

2. If in addition $E X^2 < \infty$, then almost surely

$$
\lim_{t \to \infty} \frac{1}{t} \int_0^t Y(s)\, ds \;=\; \lim_{t \to \infty} \frac{1}{t} \int_0^t A(s)\, ds \;=\; \frac{E X^2}{2\, E X}.
$$

   If $E X^2 = \infty$, both time averages diverge to $+\infty$ almost surely.

The function $y \mapsto \frac{1}{EX}\int_y^\infty (1-F(u))\,du$ is the tail of the *equilibrium* distribution, whose density is $(1-F(u))/EX$ on $u \ge 0$. It is a probability distribution because $\int_0^\infty (1 - F(u))\,du = E X$.

At the boundary $y = 0$ the limit in part 1 equals $1$. This matches $Y(s) > 0$ for all $s$, and $A(s) > 0$ off the null set of renewal epochs.

**Pathwise versus fixed-time.** Both parts are statements about time averages along a sample path. They need no nonarithmetic (non-lattice) hypothesis on $F$. The theorem does *not* assert that $P(Y(t) > y)$ converges as $t \to \infty$. A nonarithmetic law is a sufficient hypothesis in the corresponding fixed-time renewal limit theorem. For lattice $F$, $P(Y(t) > y)$ can oscillate in $t$ while the time average still converges.

**Inspection bias.** Since $E X^2 \ge (E X)^2$, the long-run mean excess is at least $E X / 2$, with equality iff $X$ is almost surely constant. An observer arriving at a time chosen uniformly in a long window tends to land in a longer-than-typical interval.

## Proof sketch

Fix $y \ge 0$ and set $r(s) = 1\{Y(s) > y\}$. On the cycle $[S_{n-1}, S_n)$ we have $Y(s) = S_n - s$, so the reward earned in that cycle is

$$
R_n = \int_{S_{n-1}}^{S_n} 1\{S_n - s > y\}\, ds = (X_n - y)^+ .
$$

The pairs $(X_n, R_n)$ are iid, and $R_n \ge 0$. The integrated tail formula gives

$$
E R_n = E (X - y)^+ = \int_y^\infty \bigl(1 - F(u)\bigr)\, du \le E X < \infty .
$$

**The partial final cycle.** The final cycle is cut off at time $t$. Because $r \ge 0$, for every $t > 0$,

$$
\sum_{n=1}^{N(t)} R_n \;\le\; \int_0^t r(s)\, ds \;\le\; \sum_{n=1}^{N(t)+1} R_n .
$$

Divide by $t$. By the strong law, $N(t)/t \to 1/EX$ almost surely and $\frac1m \sum_{n \le m} R_n \to E R_1$. Since $(N(t)+1)/t$ has the same limit as $N(t)/t$, both bounds converge to $E R_1 / E X$. This is exactly the statement of the [Renewal-reward theorem](../renewal-processes/renewal-reward-theorem.md) for this cycle reward.

**Age.** On the $n$-th cycle, $A(s) = s - S_{n-1}$. The set of $s$ in the cycle with $A(s) > y$ has length $(X_n - y)^+$. The reward is therefore the same, and so is the limit.

**Means.** Take $r(s) = Y(s)$. The cycle reward is $\int_{S_{n-1}}^{S_n} (S_n - s)\, ds = X_n^2/2$. For the age it is $\int_{S_{n-1}}^{S_n}(s - S_{n-1})\,ds = X_n^2/2$ as well.

- If $E X^2 < \infty$, the same sandwich argument gives the limit $E X^2/(2EX)$.
- If $E X^2 = \infty$, the lower bound alone diverges. The strong law for nonnegative variables with infinite mean gives $\frac1m\sum_{n\le m} X_n^2 \to \infty$ almost surely, and $N(t)/t \to 1/EX > 0$.

## Depends on

- [Age and excess life](age-and-excess-life.md)

## Proof depends on

- [Age and excess life](age-and-excess-life.md)
- [Renewal-reward theorem](../renewal-processes/renewal-reward-theorem.md)

## Sources

- [Robert Gallager, Discrete Stochastic Processes, MIT 6.262 course notes (2011), Chapter 4, Sections 4.4 and 4.7](https://ocw.mit.edu/courses/6-262-discrete-stochastic-processes-spring-2011/resources/mit6_262s11_chap04/)

# Distribution of the maximum of a fair simple walk

For a fair simple random walk started at $0$, the law of the running maximum $M_n$ is determined by the law of the endpoint $S_n$. The tail of $M_n$ equals the point mass of $S_n$ at $a$ plus twice its tail beyond $a$. The point masses of $M_n$ are sums of two neighboring point masses of $S_n$.

## Setting and conventions

Let $X_1, X_2, \dots$ be independent random variables with $P(X_i = 1) = P(X_i = -1) = \tfrac12$. Set $S_0 = 0$ and $S_k = X_1 + \cdots + X_k$ for $k \ge 1$. For an integer $n \ge 0$, the running maximum is

$$
M_n = \max_{0 \le k \le n} S_k .
$$

The maximum includes time $0$, so $M_n \ge S_0 = 0$ always, and $M_n \le n$. For an integer $k$, the endpoint law is

$$
P(S_n = k) = \binom{n}{(n+k)/2} 2^{-n} \quad \text{if } |k| \le n \text{ and } k \equiv n \pmod 2,
$$

and $P(S_n = k) = 0$ otherwise. The only denominator is $2^n$, which is never zero.

## Statement

**Theorem.** Let $n \ge 0$ and let $a \ge 0$ be an integer. Then

$$
P(M_n \ge a) = P(S_n = a) + 2\,P(S_n > a),
$$

and

$$
P(M_n = a) = P(S_n = a) + P(S_n = a + 1).
$$

Because $S_n \equiv n \pmod 2$, at most one of the two terms on the right of the second identity is nonzero: $P(M_n = a) = P(S_n = a)$ when $a \equiv n \pmod 2$, and $P(M_n = a) = P(S_n = a+1)$ otherwise. Both sides vanish when $a > n$. For $a = 0$ the first identity reads $P(M_n \ge 0) = 1$.

## Proof

*Reflection step.* Each of the $2^n$ step sequences $(x_1, \dots, x_n) \in \{-1, 1\}^n$ has probability $2^{-n}$, so probabilities of events determined by $S_0, \dots, S_n$ are path counts divided by $2^n$. The [discrete reflection principle](discrete-reflection-principle.md) states that for integers $a \ge 1$ and $b \le a$, the number of length-$n$ paths from $0$ to $b$ that reach level $a$ equals the number of length-$n$ paths from $0$ to $2a - b$. Since $\{M_n \ge a\}$ is exactly the event that the path reaches $a$ by time $n$, dividing by $2^n$ gives

$$
P(M_n \ge a,\ S_n = b) = P(S_n = 2a - b), \qquad a \ge 1,\ b \le a .
$$

*Tail identity for $a \ge 1$.* Split according to whether $S_n \le a$ or $S_n > a$. If $S_n > a$ then $M_n \ge S_n > a$, so $\{S_n > a\} \subseteq \{M_n \ge a\}$. Summing the reflection identity over the endpoints $b \le a$, and noting that $b \mapsto 2a - b$ maps $\{b \le a\}$ bijectively onto $\{c \ge a\}$, gives

$$
P(M_n \ge a) = \sum_{b \le a} P(S_n = 2a - b) + P(S_n > a) = P(S_n \ge a) + P(S_n > a),
$$

which equals $P(S_n = a) + 2P(S_n > a)$. All sums are finite because $|S_n| \le n$.

*Tail identity for $a = 0$.* Here $P(M_n \ge 0) = 1$. The steps are symmetric, so $S_n$ and $-S_n$ have the same law and $P(S_n < 0) = P(S_n > 0)$. Hence $P(S_n = 0) + 2P(S_n > 0) = P(S_n = 0) + P(S_n > 0) + P(S_n < 0) = 1$.

*Point masses.* For every integer $a \ge 0$, $P(M_n = a) = P(M_n \ge a) - P(M_n \ge a + 1)$. Applying the tail identity at $a$ and at $a + 1 \ge 1$, and using $P(S_n > a) = P(S_n = a+1) + P(S_n > a+1)$, gives

$$
P(M_n = a) = P(S_n = a) + 2P(S_n = a+1) - P(S_n = a+1) = P(S_n = a) + P(S_n = a+1).
$$

$\blacksquare$

## Remarks

- Fairness is used twice: equal path weights $2^{-n}$ turn the lattice-path reflection count into a probability identity, and the symmetry of $S_n$ handles the boundary level $a = 0$. For a biased walk the reflected paths generally have different weights when $b\ne a$. If $b=a$, the endpoint and the number of up-steps are unchanged, so their weights agree.
- The first identity is the discrete analogue of the Brownian reflection identity $P(\max_{0\le s\le t} B_s \ge a)=2P(B_t\ge a)$ for standard Brownian motion started at zero, $t>0$ and $a\ge0$. The extra atom term $P(S_n = a)$ comes from the lattice and disappears in the scaling limit.

## Depends on

- [Running maximum of a fair simple walk](running-maximum-of-simple-random-walk.md)

## Proof depends on

- [Running maximum of a fair simple walk](running-maximum-of-simple-random-walk.md)
- [Discrete reflection principle](discrete-reflection-principle.md)
- [Finite path counting](finite-path-counting.md)

## Sources

- [Kyle Siegrist, Probability, Mathematical Statistics, and Stochastic Processes, The Simple Random Walk, The Maximum Position](https://www.randomservices.org/random/bernoulli/Walk.html): the two parity cases give the point masses. Summing these from level $a$ to $n$ gives the tail formula.
- William Feller, *An Introduction to Probability Theory and Its Applications*, vol. I, third edition, Wiley, 1968, chapter III (fluctuations in coin tossing and random walks; reflection principle and maxima).

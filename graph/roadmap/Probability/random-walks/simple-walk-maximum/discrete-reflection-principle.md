# Discrete reflection principle for lattice paths

Reflecting a ±1 lattice path after its first visit to a positive level $a$ turns the paths that end at $b \le a$ and reach $a$ into all paths that end at $2a - b$. For a fair simple random walk this gives the joint law of the running maximum and the endpoint.

## Setting

Fix an integer $n \ge 0$. A *lattice path of length $n$* is a sequence $s = (s_0, s_1, \dots, s_n)$ of integers with $s_0 = 0$ and $|s_k - s_{k-1}| = 1$ for every $1 \le k \le n$. There are $2^n$ such paths. For an integer $c$, let $\mathcal{P}_n(c)$ be the set of lattice paths of length $n$ with $s_n = c$. For an integer $a \ge 1$, define the first visit time

$$
\tau_a(s) = \min\{k \in \{0, \dots, n\} : s_k = a\},
$$

with $\tau_a(s) = \infty$ when no such $k$ exists. Since $s_0 = 0 < a$, $\tau_a(s) \ge 1$ whenever it is finite.

Let $X_1, X_2, \dots$ be independent with $P(X_i = 1) = P(X_i = -1) = 1/2$, let $S_0 = 0$ and $S_k = X_1 + \dots + X_k$, and let

$$
M_n = \max_{0 \le k \le n} S_k
$$

be the running maximum, which includes time $0$, so $M_n \ge 0$. The path $(S_0, \dots, S_n)$ is uniformly distributed over the $2^n$ lattice paths of length $n$.

## Statement

**Lemma.** Let $n \ge 0$, $a \ge 1$ and $b \le a$ be integers. Define the reflection map $R_a$ on paths $s$ with $\tau_a(s) \le n$ by

$$
(R_a s)_k =
\begin{cases}
s_k, & 0 \le k \le \tau_a(s), \\
2a - s_k, & \tau_a(s) < k \le n.
\end{cases}
$$

Then $R_a$ restricts to a bijection

$$
\{s \in \mathcal{P}_n(b) : \tau_a(s) \le n\} \longrightarrow \mathcal{P}_n(2a - b),
$$

and $R_a$ is its own inverse. Consequently

$$
P(M_n \ge a,\ S_n = b) = P(S_n = 2a - b).
$$

Explicitly, the common value is $2^{-n}\binom{n}{(n + 2a - b)/2}$ when $n + b$ is even and $2a - b \le n$, and $0$ otherwise. The two sides vanish together: $2a - b \equiv b \pmod 2$, and $2a - b \ge a \ge 1$, so the bound $|2a - b| \le n$ reduces to $2a - b \le n$.

**Boundary cases.** When $b = a$, every path ending at $a$ reaches $a$, reflection maps $\mathcal{P}_n(a)$ onto itself (it can change the suffix after the first hit), and the identity reads $P(S_n = a) = P(S_n = a)$. When $n < a$, no path reaches $a$ and $2a - b \ge a > n$, so both sides are $0$. The hypothesis $b \le a$ matters: for $b > a$ every path ending at $b$ reaches $a$, the reflected endpoint $2a - b$ lies below $a$, and the stated identity fails in general.

## Proof sketch

*$R_a$ produces lattice paths.* For $k > \tau_a(s)$ the increments of $R_a s$ are $-(s_k - s_{k-1})$, which are still $\pm 1$. At $k = \tau_a(s) + 1$ the path continues from $(R_a s)_{\tau_a(s)} = a = 2a - a$, so no jump appears. The endpoint is $2a - s_n = 2a - b$.

*First visit times agree.* The prefix up to $\tau_a(s)$ is unchanged, so $\tau_a(R_a s) = \tau_a(s)$.

*The map lands on every path to $2a - b$.* Let $s' \in \mathcal{P}_n(2a - b)$. Since $s'_0 = 0 < a \le 2a - b = s'_n$ and steps are $\pm 1$, the path takes the value $a$ at some time, so $\tau_a(s') \le n$. Applying $R_a$ to $s'$ gives a path ending at $2a - (2a - b) = b$ that reaches $a$. Because $R_a$ preserves $\tau_a$, applying it twice reflects the same suffix twice and returns the original path. So $R_a$ is an involution, and the two sets are in bijection.

*Probability.* Each lattice path of length $n$ has probability $2^{-n}$ under the fair walk. The event $\{M_n \ge a, S_n = b\}$ is the event that the path lies in $\mathcal{P}_n(b)$ and has $\tau_a \le n$. The bijection equates its count with $|\mathcal{P}_n(2a - b)|$, which gives the probability identity. The binomial formula counts the paths with $(n + c)/2$ up-steps for $c = 2a - b$.

## Depends on

- [Running maximum of a fair simple walk](running-maximum-of-simple-random-walk.md)

## Proof depends on

- [Running maximum of a fair simple walk](running-maximum-of-simple-random-walk.md)
- [Finite path counting](finite-path-counting.md)

## Sources

- Kyle Siegrist, *Probability, Mathematical Statistics, and Stochastic Processes*, The Simple Random Walk, The Maximum Position: [randomservices.org/random/bernoulli/Walk.html](https://www.randomservices.org/random/bernoulli/Walk.html)
- W. Feller, *An Introduction to Probability Theory and Its Applications*, vol. I, 3rd ed., Wiley, 1968, chapter III (fluctuations in coin tossing and random walks; the reflection principle).

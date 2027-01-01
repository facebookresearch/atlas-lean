# Stationary ergodic sequences and their shifts

Let $I$ be either $\mathbb Z$ or $\mathbb N_0=\{0,1,2,\ldots\}$. Let $(Z_i)_{i\in I}$ be real-valued random variables on a common probability space. Write $E=\mathbb R^I$ with its product Borel sigma-algebra, and let $\mu$ be the law of the measurable path $Z=(Z_i)_{i\in I}$ on $E$. The left shift is the measurable map $\theta:E\to E$ defined by $(\theta z)_i=z_{i+1}$ for $i\in I$.

The sequence is **stationary** if $\mu(\theta^{-1}A)=\mu(A)$ for every measurable $A\subseteq E$, where $\theta^{-1}A$ denotes the preimage. A stationary sequence is **ergodic** if every measurable $A\subseteq E$ satisfying $\mu(A\triangle\theta^{-1}A)=0$ has $\mu(A)\in\{0,1\}$, where $\triangle$ denotes symmetric difference.

On $(E,\mu)$ the coordinate random variables have joint law $\mu$. Writing $f(z)=z_0$, the coordinate at time $i$ is $f(\theta^i z)$. For $I=\mathbb Z$, the shift is invertible with measurable inverse given by $(\theta^{-1}z)_i=z_{i-1}$, so this representation also holds for negative times. No shift on the original probability space is needed.

## Sources

- László Györfi and Gusztáv Morvai, “Queueing for ergodic arrivals and services,” in *Limit Theorems in Probability and Statistics*, Vol. II, 2002, pp. 127–141, [open copy](https://arxiv.org/pdf/0709.2330), §2.1, Theorem 1 and proof Step 2 (numbered pp. 1 and 3). The definitions express the theorem's stationarity and ergodicity conditions using the left shift on paths from Step 2.

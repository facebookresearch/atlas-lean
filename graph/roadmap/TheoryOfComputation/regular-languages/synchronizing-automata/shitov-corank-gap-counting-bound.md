# Shitov’s count of gaps between coranks

Let $\mathcal A$ be a synchronizing complete deterministic finite automaton on $n\ge 1$ states with state set $Q$. The *corank* of a word $w$ is $n-|Q\cdot w|$. For $0\le i<n$ let $\lambda_i$ be the least length of a word of corank at least $i$, and put $\lambda_n=+\infty$. Let $\rho$ be the least $j\in\{0,\ldots,n-1\}$ with $\lambda_{j+1}-\lambda_j>n$. For $1\le i\le\lfloor n/2\rfloor$, let $s_i$ count the indices $0\le j\le\rho$ with $\lambda_{j+1}-\lambda_j\in\{2i-1,2i\}$. Then

$$
\operatorname{rt}(\mathcal A)\le \frac{7}{48}n^3+2\sum_{r=\rho}^{\lfloor n/2\rfloor}\min\!\left\{\frac{r^2}{4},\sum_{i=1}^r i s_i\right\}+3n^2.
$$

## Depends on

- [Synchronizing automata and reset words](synchronizing-automata-and-reset-words.md)

## Proof depends on

- [A short word removes a target state from the image of a subset or compresses that subset](short-word-avoids-or-compresses.md)
- [The Pin–Frankl bound for compressing a subset](pin-frankl-subset-compression.md)

## Expansion

Isolate the estimate $\lambda_\rho<n^2$ (Observation 4) and the one-step increase in corank (Theorem 5). The latter combines the rank plateau argument of Theorem 2 with the Pin–Frankl step of Theorem 3.

## Sources

- Y. Shitov, [“An Improvement to a Recent Upper Bound for Synchronizing Words of Finite Automata”](https://doi.org/10.25596/jalc-2019-367), *Journal of Automata, Languages and Combinatorics* 24 (2019), 367–373, §§2–3, definitions before Observation 4 and Theorem 5; Corollary 6, p. 369.

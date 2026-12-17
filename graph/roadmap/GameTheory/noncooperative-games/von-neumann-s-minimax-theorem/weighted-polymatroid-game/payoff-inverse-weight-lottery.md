# A subset bounds the maximizer's payoff

Let $E$ be finite with decidable equality, $w_i>0$ real, and $S\subseteq E$ nonempty. Suppose
$x\in\mathbb R^E$ is nonnegative, $x(T)=\sum_{i\in T}x_i\le f(T)$ for all subsets $T$, and
$x(E)=f(E)$, for a real set function $f$. The minimizer draws from $S$ with probabilities
$(1/w_i)/D(S)$, where $D(S)=\sum_{j\in S}w_j^{-1}$. For coordinate payoffs $w_i x_i$ the expected
payoff then equals $x(S)/D(S)$ and is at most $f(S)/D(S)$.

## Sources

- Hellerstein and Lidbetter, *European Journal of Operational Research* 305 (2023), 979–988; open version [arXiv:2104.10236v3](https://arxiv.org/pdf/2104.10236v3), 17 October 2021, §4.1, p. 12, Lemma 2 and its preceding payoff identity. The bound itself uses no monotonicity, normalization or submodularity assumption on $f$.

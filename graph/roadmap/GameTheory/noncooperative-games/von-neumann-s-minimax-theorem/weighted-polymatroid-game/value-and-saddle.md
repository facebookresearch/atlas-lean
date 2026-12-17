# Value and saddle strategies of the weighted polymatroid game

Let $E$ be finite and nonempty with decidable equality. Let $f:2^E\to\mathbb R$ satisfy
$f(\varnothing)=0$, $f(A)\le f(B)$ for $A\subseteq B$, and
$f(A\cap B)+f(A\cup B)\le f(A)+f(B)$ for all $A,B\subseteq E$. Fix real weights $w_i>0$.
The maximizer chooses a base point directly: a vector $x\ge 0$ with $x(T)\le f(T)$ on every
subset and $x(E)=f(E)$, where $x(T)=\sum_{i\in T}x_i$. The minimizer chooses probabilities
$p_i\ge 0$ summing to $1$. The maximizer's expected payoff is $U(x,p)=\sum_i p_i w_i x_i$.

The maximin $v=\sup_x\inf_p U(x,p)$ is the least of the ratios $f(S)/D(S)$ over nonempty
subsets, with $D(S)=\sum_{j\in S}w_j^{-1}$. Some base $x$ guarantees at least $v$ against every
lottery. For every minimizing $S$, the lottery $p^S$ assigning $(1/w_i)/D(S)$ to $i\in S$
and zero elsewhere holds every base to at most $v$, and $U(x,p^S)=v$.

## Sources

- Hellerstein and Lidbetter, *European Journal of Operational Research* 305 (2023), 979–988; open version [arXiv:2104.10236v3](https://arxiv.org/pdf/2104.10236v3), 17 October 2021, §4.1, Lemma 2 (p. 12) and Theorem 4 (pp. 13–14). This uses the convex base action space from §2.2 and asserts existence rather than the paper's decomposition formula for the base.

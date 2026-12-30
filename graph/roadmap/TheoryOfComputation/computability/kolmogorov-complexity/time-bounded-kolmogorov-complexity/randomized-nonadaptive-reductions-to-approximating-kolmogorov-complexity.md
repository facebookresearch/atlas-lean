# Randomized non-adaptive reductions to approximating Kolmogorov complexity

Any computable language with an honest randomized polynomial-time non-adaptive reduction to approximating Kolmogorov complexity within an additive $\omega(\log n)$ lies in $\mathsf{AM}\cap\mathsf{coAM}$, while every $\mathsf{NEXP}$ language reduces this way to $O(\log n)$-approximation.

For a natural-valued tolerance $\beta$, an additive approximation oracle $O$ returns a natural number satisfying $|O(q)-K(q)|\le\beta(|q|)$ for every binary string $q$, where $K$ is [plain Kolmogorov complexity](../k.md). The same reduction must work for every such oracle, with no computability requirement on the oracle. We use $\lfloor\log_2 n\rfloor$ for logarithms in asymptotic bounds.

On input $x$ of length $n$, the reduction draws a uniform bit string of polynomial length. A polynomial-time algorithm produces the whole query list from $x$ and the random string before seeing any answers. A second polynomial-time algorithm uses $x$, the same random string and the list of replies to decide membership. It receives each reply capped at $|q|+c$ for a fixed natural number $c$, so even large tolerances allow polynomial-size replies. One can choose $c$ with $K(q)\le |q|+c$ for all $q$, in which case capping preserves the approximation bound.

Polynomial honesty means that for some integer $d>0$ and all sufficiently large $n$, every query on every random string satisfies $|q|^d\ge n$. Inverse-polynomial advantage means that on every input, for every admissible oracle, the probability of a correct decision is at least $1/2+1/(p(n)+2)$ for a fixed polynomial $p$ with natural coefficients. Constant advantage takes $p$ constant.

1. If a computable language $L$ has such an honest reduction with inverse-polynomial advantage for some $\beta=\omega(\log n)$, then $L\in\mathsf{AM}\cap\mathsf{coAM}$.
2. For every $L\in\mathsf{NEXP}$ and every $\beta=O(\log n)$, there is such an honest reduction with constant advantage to $\beta$-approximating $K$.
3. If CNF satisfiability has a reduction as in item 1, then the polynomial hierarchy collapses: $\mathsf{PH}=\Sigma_k^p$ for some $k\ge 0$.
4. Let $H(n,s)$ be computable and map seeds $s$ of computable length $\ell(n)<n$ to $n$-bit strings for each $n>0$, with $n-\ell(n)=\omega(\log n)$. An [avoiding oracle](../../../pseudorandomness-and-one-way-functions/worst-case-characterizations-of-one-way-functions/hitting-set-generators-and-avoidance.md) takes values in $\{0,1\}$, rejects every output of this generator and accepts at least half of the strings at each positive length. If a computable $L$ has an honest reduction with inverse-polynomial advantage that works for every such oracle, then $L\in\mathsf{AM}\cap\mathsf{coAM}$.

## Remarks

The source's claims beyond the statement above.

For $\beta=\omega(1)$ the approximation problem is robust to the choice of universal machine and for $\beta=O(\log n)$ to the prefix-free variant.

The previous best upper bound for languages reducible to $\omega(\log n)$-approximation was $\mathsf{EXPSPACE}$; with adaptive queries, approximating $K$ even within a factor $|q|^{1-\epsilon}$ is hard for $\mathsf{PSPACE}$.

## Expansion

Fix the reduction $M$ and an input $x$, let $\pi(q)$ be the probability over the reduction's randomness and a random query index that $q$ is the query asked, and use the context-sensitive oracle $J^M_x(q)=\lceil\log 1/\pi(q)\rceil$, which is $\beta$-close to $K(q)$ for all but a small fraction of queries. For every sufficiently long $x$ one builds a context-insensitive $\beta$-approximation $K'$ of $K$ that agrees with $J$ on all queries of most runs, so $M^J$ computes $L$ with advantage $\epsilon/2$; the argument picks the first failing $x$, which has low Kolmogorov complexity, and honesty ties $|x|$ to the query lengths. Each value of $J$ is an approximate counting problem, solvable in $\mathsf{AM}\cap\mathsf{coAM}$; to make Merlin's answers consistent, a random shift $J[\gamma]$ with $\gamma\in[0,1)$ is used, and for a random $\gamma$ the computation $M^{J[\gamma]}$ is simulated in $\mathsf{AM}\cap\mathsf{coAM}$. Item 2 is due to Hirahara, item 3 follows from item 1 because $\mathsf{SAT}\in\mathsf{AM}\cap\mathsf{coAM}$ collapses $\mathsf{PH}$, and item 4 holds because a Kolmogorov oracle avoids the range of any computable hitting set generator.

## Sources

- Michael Saks and Rahul Santhanam, "On Randomized Reductions to the Random Strings", *37th Computational Complexity Conference (CCC 2022)*, LIPIcs, 2022, https://doi.org/10.4230/LIPIcs.CCC.2022.29 (Theorem 3 with Corollaries 4 and 5, Section 1.1.1, proof overview in Section 1.2).

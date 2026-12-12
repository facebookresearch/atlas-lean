# Madiman–Tetali fractional upper and lower entropy inequalities

Joint entropy is bounded above by a fractional-covering combination of conditional subset entropies and below by a fractional-packing combination, refining Shearer's and Han's inequalities.

**Theorem (Madiman–Tetali, 2010).** Let $n \ge 1$ and let $X_1, \ldots, X_n$ be jointly distributed discrete random variables with finite entropies. For nonempty $s \subseteq [n]$ write $X_s = (X_i)_{i \in s}$, $s^c = [n] \setminus s$, and $X_{<s} = (X_j : j < \min s)$, with empty tuples treated as constants (so conditioning on them has no effect). A function $\alpha$ from the nonempty subsets of $[n]$ to $[0, \infty)$ is a fractional covering if $\sum_{s \ni i} \alpha(s) \ge 1$ for every $i \in [n]$, and a fractional packing if $\sum_{s \ni i} \alpha(s) \le 1$ for every $i \in [n]$. Then for every fractional covering $\alpha$ and every fractional packing $\beta$,

$$
\sum_{s \ne \emptyset} \beta(s)\, H(X_s \mid X_{s^c}) \le H(X_1, \ldots, X_n) \le \sum_{s \ne \emptyset} \alpha(s)\, H(X_s \mid X_{<s}).
$$

Dropping the conditioning in the upper bound gives Shearer's inequality.

## Expansion

Upper bound: expand $H(X_s \mid X_{<s})$ by the chain rule over the elements of $s$ in increasing order; the term for $i \in s$ is $H(X_i \mid X_{<\min s}, X_{s \cap [1, i)})$, and since the conditioning variables are indexed by a subset of $[1, i)$, it is at least $H(X_i \mid X_{[1, i)})$. Hence

$$
\sum_{s} \alpha(s) H(X_s \mid X_{<s}) \ge \sum_{i=1}^{n} \Bigl(\sum_{s \ni i} \alpha(s)\Bigr) H(X_i \mid X_{[1, i)}) \ge \sum_{i=1}^{n} H(X_i \mid X_{[1, i)}) = H(X_{[n]}),
$$

using that each coverage coefficient is at least $1$ and conditional entropies are nonnegative. Lower bound: $H(X_s \mid X_{s^c}) = \sum_{i \in s} H(X_i \mid X_{s^c}, X_{s \cap [1,i)})$, and the conditioning set contains $[1, i)$, so each term is at most $H(X_i \mid X_{[1, i)})$; the coverage coefficients of $\beta$ are at most $1$, so the weighted sum is at most $H(X_{[n]})$.

Key unstated prerequisites needed before this node is ready for formalization:

- Chain rule for entropy and monotonicity of conditional entropy under conditioning.
- Fractional coverings and packings of a ground set by subsets.

## Depends on

- [Shearer's entropy inequality for every cover multiplicity](shearer-entropy-inequality-general.md)
- [Conditional Shannon entropy given a sub-$\sigma$-algebra](../../entropy-and-mutual-information/conditional-entropy-and-mutual-information/conditional-shannon-entropy.md)

## Proof depends on

- [Shearer's entropy inequality for every cover multiplicity](shearer-entropy-inequality-general.md)
- [Conditional Shannon entropy given a sub-$\sigma$-algebra](../../entropy-and-mutual-information/conditional-entropy-and-mutual-information/conditional-shannon-entropy.md)
- [Submodularity of marginal entropy](shearer-marginal-entropy-submodular.md)
- [Chain rule for mutual information](../../entropy-and-mutual-information/conditional-mutual-information/finite-mutual-information-chain-rule.md)

## Sources

- M. Madiman and P. Tetali, "Information inequalities for joint distributions, with interpretations and applications", *IEEE Transactions on Information Theory* 56(6) (2010), 2699–2713, [doi:10.1109/TIT.2010.2046253](https://doi.org/10.1109/TIT.2010.2046253) (main upper and lower bounds via fractional coverings and packings).

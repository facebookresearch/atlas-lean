# Dense truncation of palindrome routing cost

Fix $\varrho>0$. For $i\ge1$, let $h_i$ be the supremum of $\sum_{a\ge0}p_a/(a+1)$ over probability vectors with $p_a\le(a+1)2^{-(i-1)}$. Set

$$H_*(\varrho)=\tfrac12\sup\left\{\sum_{i\ge0}h_{i+1}u_i:0\le u_i\le1,\ \sum_{i\ge0}2^{-i-1}u_i\le\varrho\right\}.$$

For every $\epsilon>0$ there is $c>0$ such that for all $d\ge1$ and marked lists $x$ of length $j\ge1$ with $j/N=\varrho$, the probability of

$$
C_d(x)+\log_2((N)_j/N^j)>
 j\left[H_*(\varrho)+\frac{-\varrho-(1-\varrho)\log(1-\varrho)}{\varrho\log 2}+\epsilon\right]
$$

is at most $e^{-cj}$. Use $0\log0=0$ when $\varrho=1$. The constant may depend on $\varrho$ and $\epsilon$, not on the placement of the marked list.

## Depends on

- [Alternating-cycle routing cost of a marked list](thorp-palindrome-routing-cycle-cost.md)

## Proof depends on

The source uses a dense exponential moment for routing cost and a factorial normalization estimate. The entropy correction belongs to the normalized cost, not to its recursive definition.

## Sources

- [Pinned statement and conventions](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ThorpRouting.lean#L862-L894).
- [Named Lean proof for this block](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/ThorpRouting/Dense/Main.lean).
- [Comparator configuration and permitted axioms](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ThorpRouting.json).
- [Scope of the earlier nine-block formalization](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/238.md#scope).
- The only source given for this statement is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read; we have not checked the statement against a source.

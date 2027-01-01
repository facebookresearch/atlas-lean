# High-height routing moments under fixed low switches

There are absolute $b,\delta,C>0$ and a positive integer $J_0$ such that for every marked list $x$ of size $j$, and $J\ge J_0$,

$$
\log_2\mathbb E\,2^{bC_{\ge J}(x)}\le Cj2^{-bJ},\qquad
\log_2\mathbb E\,2^{bC_d(x)}\le Cj(j/N)^\delta.
$$

For every split $d=s+r$ with nonnegative integer $r,s$, the first bound also holds with $J\ge J_0$ and **$2s<J$** if the second butterfly and the low array of the first are fixed arbitrarily. Use the same recursive assembly of the low and high arrays as in the routing-cost definition. In this assertion the expectation is over just the independent fair bits in the high array of the first butterfly. The bound is uniform in the fixed choices. The second bound above is for the fully random law; no conditional version of it is asserted here.

## Depends on

- [Alternating-cycle routing cost of a marked list](thorp-palindrome-routing-cycle-cost.md)

## Proof depends on

The source proves the restricted moment in the frozen environment with a separate argument. It does not obtain it by conditioning the inequality for the fully random law.

## Sources

- [Pinned statement and conventions](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ThorpRouting.lean#L2269-L2293).
- [Named Lean proof for this block](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/ThorpRouting/HighTail/Main.lean).
- [Comparator configuration and permitted axioms](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ThorpRouting.json).
- [Scope of the earlier nine-block formalization](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/238.md#scope).
- The only source given for this statement is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read; we have not checked the statement against a source.

# Exponential butterfly saving at sparse Specht levels

There are $C>0$ and a positive integer $d_0$ such that for every relabelled Specht space with $1\le k<N$ and $d^{3/4}\le\log(N/k)$, and in both orientations,

$$
\|T\|^2\le e^{Ck}(k/N)^{k/4},\qquad
 d\ge d_0\ \Longrightarrow\ \|T\|^2\le(k/N)^{k/4}.
$$

The exponential factor is a uniform correction for the finite range of dimensions below $d_0$; it is not part of the large-dimension conclusion.

## Depends on

- [Butterfly permutations and their palindromes](thorp-butterfly-palindrome-model.md)

## Proof depends on

The source separates an eventual logarithmic contact bound from a finite-dimensional correction. The sparse-regime hypothesis is explicit and cannot be dropped.

## Sources

- [Pinned statement and conventions](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ThorpRouting.lean#L2552-L2561).
- [Named Lean proof for this block](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/ThorpRouting/SparseSaving/Main.lean).
- [Comparator configuration and permitted axioms](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ThorpRouting.json).
- [Scope of the earlier nine-block formalization](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/238.md#scope).
- The only source given for this statement is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read; we have not checked the statement against a source.

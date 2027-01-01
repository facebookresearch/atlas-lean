# Sparse contact bounds for the butterfly operator

There are absolute $C_*,C>0$ such that for all $d\ge1$, all relabelled Specht spaces with $1\le k<N$, and either orientation,

$$
\|T\|^2\le \min\{1,(C_*dk/N)^{k/2}\},\qquad
k=1\ \Longrightarrow\ T=0,\qquad
\|T\|^2\le C^k(1+d)^{Ck}(k/N)^{k/2}.
$$

The assertion $T=0$ is about the whole level-one operator. The two quantitative bounds are for the squared norm.

## Depends on

- [Butterfly permutations and their palindromes](thorp-butterfly-palindrome-model.md)

## Proof depends on

The proof uses the contact estimate for sparse levels and a separate level-one cancellation. The last bound follows with the dimension-dependent factor kept explicit.

## Sources

- [Pinned statement and conventions](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ThorpRouting.lean#L1152-L1163).
- [Named Lean proof for this block](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/ThorpRouting/Contact/Main.lean).
- [Comparator configuration and permitted axioms](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ThorpRouting.json).
- [Scope of the earlier nine-block formalization](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/238.md#scope).
- The only source given for this statement is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read; we have not checked the statement against a source.

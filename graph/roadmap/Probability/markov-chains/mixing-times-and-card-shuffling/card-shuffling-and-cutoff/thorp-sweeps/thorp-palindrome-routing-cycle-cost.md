# Alternating-cycle routing cost of a marked list

For a realization of the palindrome coins and an injective marked input list, the routing cost $C_d$ is zero in dimension zero. At a higher node, first apply the root switch of the inverse butterfly to the marked list, splitting the switched list by its first bit. Each child receives the tails in its fiber and the two coin arrays restricted to that child. Changing the root bit leaves each tail unchanged. For a fixed tail both first bits are XORed with the same switch, so labels routed to one child have distinct tails.

If the child palindromes are $p_0,p_1$, the alternating permutation maps $(0,y)$ to $(1,y)$ and $(1,y)$ to $(0,p_0^{-1}p_1y)$. The node contributes one for each distinct orbit contained entirely in the switched marked image. Add both recursive child costs. At the root of a dimension-$h$ subproblem the height is $h$; $C_{\ge J}$, for a positive integer $J$, is $C_d$ minus its sum of node contributions at heights at most $J-1$, using the same coins and lists for both costs.

For the two-block conditioning, write the word as its first $r$ bits then its last $s$ bits, at dimension $s+r$. The first butterfly's low array is indexed by an $r$-bit prefix and a height-$s$ switch index, and its high array by an $s$-bit tail and a height-$r$ switch index. A height-$h$ switch index is either a root index (an $(h-1)$-bit tail) or a pair of a first bit and a child switch index. Within the first $r$ levels, a root switch reads the high array at the given $s$-bit tail and the corresponding high recursion index. On a child step prepend that child's bit to the low array's prefix and to the recursive child part of the high index. After all $r$ high levels, read the low array at the descended prefix and the remaining switch index. In particular, if $r=0$, only the low array at the empty prefix is read.

## Depends on

- [Butterfly permutations and their palindromes](thorp-butterfly-palindrome-model.md)
- [Marked-list transition and reflected butterfly kernels](thorp-marked-list-reflected-kernels.md)

## Sources

- [Alternating cycles and the full and truncated routing costs](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ThorpRouting.lean#L2152-L2274), [high- and low-switch array assembly](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ThorpRouting.lean#L2088-L2115).
- [Pinned nine-block comparator and corresponding definitions](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ThorpRouting.lean#L2567-L2577).
- [Scope of the earlier nine-block formalization](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/238.md#scope).
- The only source given for this statement is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read; we have not checked the statement against a source.

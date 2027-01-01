# Marked-list transition and reflected butterfly kernels

For $0\le j\le N$, let $\mathcal X_{d,j}$ be the injective ordered lists of $j$ words of $X_d$; its size is $m=(N)_j$, including $m=1$ for the empty list. For a specified order of the coordinates, conjugate the butterfly by the corresponding coordinate relabeling. Its matrix $A$ on $\mathcal X_{d,j}$ has entry $A(x,y)$ equal to the probability that this butterfly takes $x$ to $y$. The two reflected kernels are $AA^{\mathsf T}$ and $A^{\mathsf T}A$; both are denoted by $H$ when the orientation is specified separately.

For the fixed-orientation palindrome $P_d$, write $p_d(x,y)$ for the probability that the palindrome takes $x$ to $y$. For real $a>0$, its scaled row moment is $M_x(a)=m^{-1}\sum_y (m p_d(x,y))^{1+a}$. A list remains injective under the permutations. In estimates involving scale $N^j$ instead of $m$, only the normalization changes: the sums are still over $\mathcal X_{d,j}$.

## Depends on

- [Butterfly permutations and their palindromes](thorp-butterfly-palindrome-model.md)

## Sources

- [Coordinate relabeling and reflected kernels](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ThorpRouting.lean#L1451-L1471), [palindrome list transition probability and scaled row moment](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ThorpRouting.lean#L393-L412).
- [Pinned nine-block comparator and corresponding definitions](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ThorpRouting.lean#L2567-L2577).
- [Scope of the earlier nine-block formalization](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/238.md#scope).
- The only source given for this statement is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read; we have not checked the statement against a source.

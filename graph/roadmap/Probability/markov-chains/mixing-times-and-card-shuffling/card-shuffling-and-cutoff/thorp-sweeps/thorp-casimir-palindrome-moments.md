# Casimir bounds for palindrome moments and mixing

There are absolute $a,C>0$ such that for every dimension, every $1\le j\le N$, and every marked list $x$ of size $j$,

$$M_x(1/64)^{64/65}\le e^{CL(N,j)}.$$

For every relabelled Specht space with $k>0$, one also has $\|K\|\le e^{-aL(N,k)}$ and $D\operatorname{Tr}(K^{65})\le e^{CL(N,k)}$. There is a positive integer $\ell$ such that for every sequence of deterministic starting decks, the total-variation distance of the physical pair-step shuffle from uniform after $\ell d$ steps tends to zero as $d\to\infty$. The integer $\ell$ is chosen before the sequence of starts.

## Depends on

- [Marked-list transition and reflected butterfly kernels](thorp-marked-list-reflected-kernels.md)
- [Physical Thorp pair steps and Specht Fourier averages](physical-thorp-step-and-specht-averages.md)

## Proof depends on

The source separately proves the list-density bound, the level and trace-moment bounds, and physical convergence. The last clause uses the physical law, not a pointwise estimate on each palindrome realization.

## Sources

- [Pinned statement and conventions](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ThorpRouting.lean#L596-L625).
- [Named Lean proof for this block](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/ThorpRouting/Casimir/Main.lean).
- [Comparator configuration and permitted axioms](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ThorpRouting.json).
- [Scope of the earlier nine-block formalization](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/238.md#scope).
- The only source given for this statement is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read; we have not checked the statement against a source.

# Pointwise smoothing of reflected butterfly list kernels

There are an integer $u\ge1$ and a real $C$ such that for every dimension $d$, every list size $0\le j\le N$, every coordinate order, both reflected orientations and all $x,y\in\mathcal X_{d,j}$,

$$(H^u)(x,y)\le \frac{e^{Cj}}{(N)_j}.$$

For the full-list space $j=N$, the same $u,C$ give $\operatorname{Tr}(H^u)\le e^{CN}$ for $H=A^{\mathsf T}A$ and every coordinate order. This trace bound need not be close to one. The power $u$ is a number of reflected kernel iterations, not a number of elementary physical steps.

## Depends on

- [Marked-list transition and reflected butterfly kernels](thorp-marked-list-reflected-kernels.md)

## Proof depends on

The proof gets a common pointwise bound for the two orientations and separately uses the full-list diagonal sum for the trace.

## Sources

- [Pinned statement and conventions](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ThorpRouting.lean#L1631-L1652).
- [Named Lean proof for this block](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/ThorpRouting/Smoothing/Main.lean).
- [Comparator configuration and permitted axioms](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ThorpRouting.json).
- [Scope of the earlier nine-block formalization](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/238.md#scope).
- The only source given for this statement is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read; we have not checked the statement against a source.

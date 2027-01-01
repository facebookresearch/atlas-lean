# Reflected list moments and the Specht tail bound

There are $1<p\le2$ and real $C_D,C$ such that for all $0\le j\le N$, all coordinate orders, either reflected orientation, every $x\in\mathcal X_{d,j}$, and each $m\in\{(N)_j,N^j\}$,

$$
 \frac1m\sum_{y\in\mathcal X_{d,j}}(mH(x,y))^p\le e^{C_D j},\qquad
 \frac1m\sum_{y\in\mathcal X_{d,j}}(mH(y,x))^p\le e^{C_D j}.
$$

For every relabelled Specht space, either orientation of the butterfly average satisfies

$$\|T\|^2\le e^{Ck}D_{\rm tail}^{-(p-1)/p}.$$

The same $p$ occurs in the density and representation estimates. For the $N^j$ scale, the sums do not run over lists with repetitions.

## Depends on

- [Marked-list transition and reflected butterfly kernels](thorp-marked-list-reflected-kernels.md)

## Proof depends on

The proof needs both row and column moment bounds, and then a transfer from list density to the tail-diagram dimension. The transfer is for the squared operator norm.

## Sources

- [Pinned statement and conventions](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ThorpRouting.lean#L1966-L1990).
- [Named Lean proof for this block](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/ThorpRouting/Tail/Main.lean).
- [Comparator configuration and permitted axioms](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ThorpRouting.json).
- [Scope of the earlier nine-block formalization](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/238.md#scope).
- The only source given for this statement is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read; we have not checked the statement against a source.

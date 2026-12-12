# The bounded Post correspondence filter

Let $a_1,\ldots,a_n$ and $b_1,\ldots,b_n$ be two lists of words over a finite alphabet $\Sigma$. The words may be empty. The bounded Post correspondence filter consists of the strings

$$
a_1\#\cdots\#a_n\diamond b_1\#\cdots\#b_n\diamond\mathrm{bin}(K)
$$

with $1\le K\le n$ for which there are indices $i_1,\ldots,i_k\in\{1,\ldots,n\}$, repetitions allowed, with $1\le k\le K$ and

$$
a_{i_1}\cdots a_{i_k}=b_{i_1}\cdots b_{i_k}.
$$

The distinct separators $\#$ and $\diamond$ are fresh symbols outside the domino alphabet $\Sigma$ and distinct from the binary digits in the bound. They separate entries and fields, respectively; $\diamond$ denotes the source’s dollar-sign separator. The last field is the binary representation of $K$.

## Depends on

- [Well-formed BOUNDED POST CORRESPONDENCE instances](../../np-completeness/strings-and-puzzles/bounded-post-correspondence-problem/well-formed.md)
- [Feasible BOUNDED POST CORRESPONDENCE instances](../../np-completeness/strings-and-puzzles/bounded-post-correspondence-problem/bounded-post-correspondence-feasible.md)

## Proof depends on

None.

## Sources

- Petra Wolf, [“From decidability to undecidability by considering regular sets of instances”](https://doi.org/10.1016/j.tcs.2021.11.006), *Theoretical Computer Science* 899 (2022), 25–38. [arXiv:1906.08027v2](https://arxiv.org/abs/1906.08027v2), §4, Definition 5 (p. 4).

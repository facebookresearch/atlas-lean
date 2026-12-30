# Unbounded distortion

For each pair of nonnegative integers $m,n$, let $F_{m,n}$ assign a winner set to each profile of strict rankings of $m$ candidates by $n$ voters. Write $\Delta^n_m(F)$ for the [distortion](cardinal-voting-distortion.md) of $F_{m,n}$. The family $F$ has *unbounded distortion* if there exists a fixed $m$ such that, for every nonnegative integer $k$, the set

$$
\{n \in \mathbb{N} : \Delta^n_m(F) > k\}
$$

is infinite.

## Sources

Source: The definition for families of single-winner rules, with ties broken in favour of a candidate of least total utility, is from [A. D. Procaccia and J. S. Rosenschein, *The Distortion of Cardinal Preferences in Voting*, CIA 2006 (Definition 3)][procaccia2006distortion] (not read; unverified). The winner-set formulation for all voter and candidate counts, including the empty-set conventions and $0/0=0$, is introduced here.

[procaccia2006distortion]: https://doi.org/10.1007/11839354_23

# The number of kept points of a Bernoulli random subset is binomial

For a finite set `u`
of a countable type and `p ∈ [0, 1]`, the number of points kept by the random subset of `u` that
keeps each point independently with probability `p` has the binomial law `Bin(#u, p)`: the
pushforward of `setBer(u, p)` by `Set.ncard` is `binomial u.ncard p`.

## Sources

- D. Koslicki, S. White, C. Ma, A. Novikov, Bioinformatics 40 (2024) btae047, Section 2.3 (`|G^a| = ∑_{g ∈ G} χ_g` is binomial), https://doi.org/10.1093/bioinformatics/btae047.

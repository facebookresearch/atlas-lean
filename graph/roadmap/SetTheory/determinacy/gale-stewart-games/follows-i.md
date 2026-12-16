# Player I follows a strategy

For a play $x\colon\mathbb N\to A$ and a strategy $\sigma\colon A^{<\omega}\to A$, player I follows $\sigma$ in $x$ if $x(n)=\sigma(x\mathbin{\upharpoonright}n)$ for every even turn $n$. Turns are numbered from zero.

## Sources

- Y. N. Moschovakis, [*Descriptive Set Theory*](https://www.math.ucla.edu/~ynm/lectures/dst2009/dst2009.pdf), 2nd ed., AMS, 2009, §6A, pp. 217–219 (plays and strategies).
- [`MathlibExt.SetTheory.Determinacy.FollowsI`](https://github.com/facebookresearch/atlas-lean/blob/0da66c1f084735bec7271ba9366a689fd3509d33/MathlibExt/SetTheory/Determinacy/GaleStewart.lean#L64).

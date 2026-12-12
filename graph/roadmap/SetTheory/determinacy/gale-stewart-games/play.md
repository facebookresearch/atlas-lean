# The play of two strategies

For strategies $\sigma,\tau\colon A^{<\omega}\to A$, their play is the sequence $x\colon\mathbb N\to A$ defined recursively by $x(n)=\sigma(x\mathbin{\upharpoonright}n)$ at even $n$ and $x(n)=\tau(x\mathbin{\upharpoonright}n)$ at odd $n$. Here the restriction denotes the list of the first $n$ moves, in order.

## Sources

- Y. N. Moschovakis, [*Descriptive Set Theory*](https://www.math.ucla.edu/~ynm/lectures/dst2009/dst2009.pdf), 2nd ed., AMS, 2009, §6A, pp. 217–219 (plays and strategies).
- [`MathlibExt.SetTheory.Determinacy.play`](https://github.com/facebookresearch/atlas-lean/blob/0da66c1f084735bec7271ba9366a689fd3509d33/MathlibExt/SetTheory/Determinacy/GaleStewart.lean#L94).

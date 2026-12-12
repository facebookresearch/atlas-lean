# Following a strategy at the turns of one parity

Let $k$ be a natural number, $x\colon\mathbb N\to A$ a play, and $\sigma\colon A^{<\omega}\to A$ a strategy on finite histories. The play follows $\sigma$ at parity $k$ if $x(n)=\sigma(x\mathbin{\upharpoonright}n)$ whenever $n\bmod 2=k$. This imposes no condition when $k>1$.

## Sources

- Y. N. Moschovakis, [*Descriptive Set Theory*](https://www.math.ucla.edu/~ynm/lectures/dst2009/dst2009.pdf), 2nd ed., AMS, 2009, §6A, pp. 217–219 (plays and strategies).
- [`MathlibExt.SetTheory.Determinacy.Follows`](https://github.com/facebookresearch/atlas-lean/blob/0da66c1f084735bec7271ba9366a689fd3509d33/MathlibExt/SetTheory/Determinacy/GaleStewart.lean#L59).

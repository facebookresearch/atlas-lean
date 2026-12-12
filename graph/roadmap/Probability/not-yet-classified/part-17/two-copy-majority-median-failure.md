# Midpoint Median Majority

Let $D > 0$. Suppose $j$ assembled positions each have depth exactly $2D$, as for noiseless
two-copy sequence, and the remaining positions have an arbitrary finite multiset $\mathit{rest}$ of
real depths with $|\mathit{rest}| < j$. The midpoint median of all positions (both central order
statistics averaged, with repetitions counted) is $2D$. Rounding a two-copy contig depth $2D$
divided by this median returns $1$, not $2$. Wick et al. (2017), “Multiplicity”, use an assembly
median as a baseline; this strict-majority failure of the depth-only estimator is derived here.

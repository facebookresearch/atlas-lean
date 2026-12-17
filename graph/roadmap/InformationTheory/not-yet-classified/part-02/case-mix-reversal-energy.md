# The minimum case-mix imbalance that can erase a positive adjusted contrast

Use strata of positive reference masses $w_i$ summing to $1$ and treatment fraction $t$. Relative
arm weights
are $1+(1-t)d_i$ and $1-td_i$, with weighted mean shift zero. Let $G>0$ be the reference
contrast and $h_i=(1-t)y_i+t z_i$ the blended outcome. If $h$ has variance $V>0$, every
nonpositive crude contrast costs at least $G^2/V$ in mean squared relative imbalance.
Equality requires exact cancellation and a unique shift vector. The bound is attained by
valid arm weights precisely when that vector keeps both arms nonnegative in every stratum.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, Exercise VI.3, p. 660 (linear regression). Proved here: the sharp cost and attainability criterion for reversal under fixed pooled weights. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>

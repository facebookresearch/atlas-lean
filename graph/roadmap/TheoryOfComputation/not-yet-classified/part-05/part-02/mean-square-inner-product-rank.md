# Exact mean-square error of linear compression of a parity table

On the uniform $n$-bit sign cube take the rows indexed by all parities. Fix any real linear
space $V$ of row functions and let $k$ be its dimension. Replacing each parity by its
best row in $V$ gives mean squared error exactly $1-k/2^n$, averaging uniformly over both
row indices and inputs. Every choice of replacement rows in $V$ incurs at least this error.
In particular, changing the orientation of a fixed-dimensional space cannot improve the
mean-square cost for this signed inner-product communication table.

## Sources

- A. Rao and A. Yehudayoff, [*Communication Complexity and Applications*](https://doi.org/10.1017/9781108671644). The statement and proof here are this formalization’s own.

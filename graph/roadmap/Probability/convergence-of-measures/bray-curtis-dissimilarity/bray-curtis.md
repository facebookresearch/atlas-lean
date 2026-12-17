# Bray–Curtis dissimilarity

For two nonnegative real vectors $x,y$ on the same finite
index type, with positive combined total, the dissimilarity is
$\sum_i |x_i-y_i|/\sum_i (x_i+y_i)$. This real-valued definition also accepts signed vectors
and evaluates to zero when the denominator is zero, including when both vectors are zero.

## Sources

- J. R. Bray and J. T. Curtis, *An Ordination of the Upland Forest Communities of Southern Wisconsin*, Ecological Monographs 27 (1957), 325–349, doi:10.2307/1942268 (historical attribution); the finite-vector quotient is given in the `vegan` reference for `vegdist`, method `bray`.

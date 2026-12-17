# Covariance after two independent restrictions of a query

Let a query symbol and the remaining input have independent laws on finite alphabets. For
real outputs $f(a,x),g(a,x)$, fix the query in the two functions to independent draws $a,b$.
Average the covariance on the common remaining input. The original covariance equals this
average plus half the expected product $(f(a,x)-f(b,x))(g(a,x)-g(b,x))$. Thus the part
lost by using independent root symbols is an exact mixed difference, not the covariance
of the two same-symbol conditional means. In the weighted sum formula for covariance, the
root weights need only sum to one, and the remaining-input weights may be arbitrary.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 edition, Lemma 8.69 and (8.11), p. 233, give the covariance identity with the root Laplacian correction under a product probability law. The mixed-difference formulation and the weighted-sum extension not requiring probability weights on the remaining input are proved here.

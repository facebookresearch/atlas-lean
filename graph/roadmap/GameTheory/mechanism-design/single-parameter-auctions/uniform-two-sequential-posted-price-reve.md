# No sequential posted price earns more than `25 / 64`

For two buyers with independent values
uniform on `[0, 1]` (the product of two copies of Lebesgue measure restricted to `[0, 1]`), every
order `σ` and every price vector `p ≥ 0` fixed before the values are drawn give expected revenue
at most `25 / 64`. Each buyer is offered its price at most once, stopping at the first acceptance;
a value equal to its price buys. Prices above the support `[0, 1]` are allowed and never accepted.
 The two-uniform calculation is part
of exercise 2.4 of Unit 2 of the course *Simple versus optimal mechanisms*
([course notes](https://github.com/facebookresearch/atlas-lean/blob/61d6c8919b2ccb3a1c62ac410a48204d4b209b40/docs/teaching/simple-versus-optimal-mechanisms/unit-02-benchmarks-as-mechanisms.md)); the Lean
statement covers both orders and every nonnegative price vector.

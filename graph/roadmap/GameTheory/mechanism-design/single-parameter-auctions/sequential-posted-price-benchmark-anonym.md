# Neither the sequential posted-price benchmark nor the anonymous reserve benchmark dominates the other

**Neither the sequential posted-price benchmark nor the anonymous reserve benchmark dominates
the other** over independent probability laws for two buyers. For two buyers with independent values
uniform on `[0, 1]` the anonymous reserve benchmark is strictly larger (`5 / 12 > 25 / 64`). For the
capped equal-revenue buyer with cap `4` together with an independent buyer of value `1`, the
sequential posted-price benchmark is strictly larger: at least `7 / 4`, against an anonymous reserve
benchmark of `1` (`cappedEqualRevenue_exact_benchmarks`). The two directions are the two parts of
exercise 2.4 of Unit 2 of the course *Simple versus optimal mechanisms*
([course notes](https://github.com/facebookresearch/atlas-lean/blob/61d6c8919b2ccb3a1c62ac410a48204d4b209b40/docs/teaching/simple-versus-optimal-mechanisms/unit-02-benchmarks-as-mechanisms.md)). The second
direction is the existing capped equal-revenue instance of `CappedEqualRevenue` at cap `4`, not a
new calculation; the first is the two-uniform calculation of this file.

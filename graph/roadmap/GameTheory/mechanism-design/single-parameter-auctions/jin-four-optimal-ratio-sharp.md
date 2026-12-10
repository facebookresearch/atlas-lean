# Sharp OPT/AR ratio bounds for mechanisms in the four-buyer instance

In `jinFourLaws`,
every mechanism `(p, x)` satisfying `IsBayesianAdmissible jinFourLaws p x` has `ENNReal.ofReal`
of its expected total payment at most `ENNReal.ofReal (2159592 / 1000000) *
anonymousReserveBenchmark jinFourLaws`, and there exists an `IsBayesianAdmissible jinFourLaws`
mechanism whose `ENNReal.ofReal` expected total payment strictly exceeds `ENNReal.ofReal
(2159591 / 1000000) * anonymousReserveBenchmark jinFourLaws`.

## Sources

- Y. Jin, P. Lu, Z. G. Tang and T. Xiao, "Tight revenue gaps among simple mechanisms", *SIAM J. Comput.* 49(5) (2020), 927–958 (doi:10.1137/19M126178X); arXiv:1804.00480v2, §5, proof of Theorem 3 (the reported four-buyer instance). The upper bound for every Bayesian-admissible mechanism and the strict lower witness are derived here from `jinFour_isLUB_optimalRevenue` and `jinFour_anonymousReserveBenchmark_eq` for this law.

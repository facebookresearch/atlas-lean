# Sharp OPT/AR ratio bounds for mechanisms in the three-buyer instance

In `jinThreeLaws`,
every mechanism `(p, x)` satisfying `IsBayesianAdmissible jinThreeLaws p x` has `ENNReal.ofReal`
of its expected total payment at most `ENNReal.ofReal jinThreeSPM * anonymousReserveBenchmark
jinThreeLaws`, and for every `0 ≤ c < jinThreeSPM` there exists an `IsBayesianAdmissible
jinThreeLaws` mechanism whose `ENNReal.ofReal` expected total payment strictly exceeds
`ENNReal.ofReal c * anonymousReserveBenchmark jinThreeLaws`.

## Sources

- Y. Jin, P. Lu, Z. G. Tang and T. Xiao, "Tight revenue gaps among simple mechanisms", *SIAM J. Comput.* 49(5) (2020), 927–958 (doi:10.1137/19M126178X); arXiv:1804.00480v2, §5, proof of Theorem 3 (the OPT formula and AR = 1). The upper bound for every Bayesian-admissible mechanism and the strict lower witnesses for every `0 ≤ c < jinThreeSPM` are derived here from `jinThree_isLUB_optimalRevenue` for this law.

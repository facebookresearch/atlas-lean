# Randomized one-way complexity $R_\varepsilon^{\to}(f, D)$

The least one-way cost of a
randomized protocol supported on one-way deterministic protocols (`IsOneWayRandomized`)
whose worst-case error on the promise domain `D` is at most `ε` (`IsAccurateOn`). It
models non-interactive two-party communication with shared randomness, and parallels
`randComplexity` with `randOneWayCost` in place of `RandomizedProtocol.cost`. If none
meets the bound, the value is $0$ by the convention $\operatorname{sInf} \emptyset = 0$;
`exists_oneWay_optimal` states that under its hypotheses the infimum is attained. The
total-function case is $D = X \times Y$.

## Sources

- I. Kremer, N. Nisan, and D. Ron, "On randomized one-round communication complexity", *Computational Complexity* 8(1):21–49, 1999, doi:10.1007/s000370050018.
- E. Kushilevitz and N. Nisan, *Communication Complexity*, Cambridge University Press, 1997, Section 4.2, doi:10.1017/CBO9780511574948.

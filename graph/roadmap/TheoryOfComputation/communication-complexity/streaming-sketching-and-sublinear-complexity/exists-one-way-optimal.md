# Optimal one-way protocols exist

For finite nonempty input types, a nonempty
promise domain `D`, and $0 \le \varepsilon < 1/2$, some one-way deterministic protocol computing `f`
on `D` has one-way cost exactly $D^{\to}(f, D)$, and some one-way randomized protocol
`ε`-accurate on `D` has one-way cost exactly $R_\varepsilon^{\to}(f, D)$. In particular both
feasible sets are nonempty, so neither `sInf` above uses the $\operatorname{sInf} \emptyset = 0$
fallback. The total-function case is $D = X \times Y$.

## Sources

- I. Kremer, N. Nisan, and D. Ron, "On randomized one-round communication complexity", *Computational Complexity* 8(1):21–49, 1999, doi:10.1007/s000370050018.
- E. Kushilevitz and N. Nisan, *Communication Complexity*, Cambridge University Press, 1997, Section 4.2, doi:10.1017/CBO9780511574948. (not read; unverified)

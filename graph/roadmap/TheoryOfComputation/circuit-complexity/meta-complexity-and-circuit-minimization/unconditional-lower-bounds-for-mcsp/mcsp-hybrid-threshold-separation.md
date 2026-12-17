# An MCSP threshold separates adjacent hybrid distributions

In the Bernoulli truth-table hybrid, take an integer $i$ with $0\le i<t$ and $s_{i+1}-s_i>2\sqrt{N}\,n^2$. Put $k=\lfloor(s_i+s_{i+1})/2\rfloor$ and assume $k\le N$. Then the MCSP predicate with threshold $k$ has acceptance probability at least $1-2^{-n}$ under $\mu_i$ and at most $2^{-n}$ under $\mu_{i+1}$. Here acceptance means that the truth table has minimum circuit size at most $k$.

## Depends on

- [Bernoulli truth-table hybrid for MCSP](mcsp-bernoulli-hybrid.md)
- [The Minimum Circuit Size Problem MCSP and Gap-MCSP](../../minimum-circuit-size-problem/minimum-circuit-size-problem.md)

## Proof depends on

- [Concentration of circuit complexity under product distributions](concentration-of-circuit-complexity.md)

## Sources

- Alexander Golovnev, Rahul Ilango, Russell Impagliazzo, Valentine Kabanets, Antonina Kolokolova, and Avishay Tal, "AC^0[p] Lower Bounds Against MCSP via the Coin Problem", International Colloquium on Automata, Languages, and Programming (ICALP), 2019, doi:10.4230/LIPIcs.ICALP.2019.66, Section 4, proof of Theorem 4.1, p. 66:7, applying Theorem 3.1.

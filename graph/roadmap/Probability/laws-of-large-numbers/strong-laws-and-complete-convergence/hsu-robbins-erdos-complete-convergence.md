# Hsu-Robbins-Erdős theorem on complete convergence

The sample mean of i.i.d. variables converges completely, meaning the deviation probabilities are summable for every epsilon, exactly when the variance is finite.

**Theorem (Hsu and Robbins; Erdős).** Let $X,X_1,X_2,\dots$ be independent identically distributed real random variables and $S_n=X_1+\dots+X_n$. Then

$$
\sum_{n=1}^{\infty}P\big(|S_n-n\mu|>\varepsilon n\big)<\infty\quad\text{for every }\varepsilon>0
$$

for some $\mu\in\mathbb{R}$ if and only if $EX^2<\infty$, and then $\mu=EX$. Hsu and Robbins proved that finite variance suffices; Erdős proved necessity.

## Expansion

Sufficiency splits $P(|S_n-n\mu|>\varepsilon n)$ into the probability that some summand exceeds $\delta n$, summable by $\sum nP(|X|>\delta n)<\infty\iff EX^2<\infty$, and a moderate part bounded by high moments of truncated sums. Necessity uses symmetrization and the inequality relating $P(\max_{k\le n}|X_k|>2\varepsilon n)$ to $P(|S_n|>\varepsilon n)$, so summability forces $\sum_nnP(|X|>\varepsilon n)<\infty$. Pages needed: complete convergence as a definition, symmetrization inequalities and the moment-tail summation identity.

## Depends on

- [Strong law for pairwise independent variables with bounded second moments](../strong-law-of-large-numbers/ae-tendsto-sum-div-sub-sum-integral-div.md)

## Proof depends on

- [Strong law for pairwise independent variables with bounded second moments](../strong-law-of-large-numbers/ae-tendsto-sum-div-sub-sum-integral-div.md)
- [Kolmogorov's maximal inequality for finitely-valued variables](../kolmogorov-maximal-inequality-theorem/kolmogorov-maximal-inequality.md)

## Sources

- P. L. Hsu and H. Robbins, Complete convergence and the law of large numbers, Proceedings of the National Academy of Sciences of the USA 33(2) (1947), 25-31, main theorem, <https://doi.org/10.1073/pnas.33.2.25>
- P. Erdős, On a theorem of Hsu and Robbins, Annals of Mathematical Statistics 20(2) (1949), 286-291, main theorem, <https://doi.org/10.1214/aoms/1177730037>

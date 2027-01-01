# Young's Condorcet maximum likelihood theorem

In Condorcet's model where each voter judges every pair of alternatives correctly with the same probability above one half, independently, the maximum likelihood estimates of the true ranking are exactly the Kemeny rankings.

**Setting.** Let $A$ be finite with $m\ge 2$ and let $L^*\in\mathcal{L}(A)$ be an unknown true ranking. Each of $n\ge 1$ voters reports, for every unordered pair $\{a,b\}$, which of $a,b$ is better; voters and pairs are independent, and each report agrees with $L^*$ with probability $p\in(\tfrac12,1)$. Reports need not be transitive. Let $n_{ab}$ be the number of voters reporting $a$ better than $b$.

**Theorem (Young 1988).** For every observed report profile, the likelihood of a candidate ranking $L$ is

$$
\mathcal{P}(\text{reports}\mid L)=\prod_{a\,L\,b}p^{\,n_{ab}}(1-p)^{\,n_{ba}}=(1-p)^{n\binom{m}{2}}\left(\frac{p}{1-p}\right)^{\sum_{a\,L\,b}n_{ab}},
$$

so the maximum likelihood rankings are exactly

$$
\arg\max_{L\in\mathcal{L}(A)}\ \sum_{a\,L\,b} n_{ab},
$$

the Kemeny rankings of the profile.

**Conventions.** The ratio $p/(1-p)$ is well defined and exceeds $1$ because $p\in(\tfrac12,1)$; for $0<p<\tfrac12$ the estimator would reverse, and for $p=\tfrac12$ every ranking is a maximizer. When voters submit linear orders, the same conclusion holds for the Mallows model with dispersion $(1-p)/p$, whose normalizing constant does not depend on $L$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Young, H. P. (1988). [Condorcet's Theory of Voting](https://doi.org/10.2307/1961757). American Political Science Review 82, 1231-1244.

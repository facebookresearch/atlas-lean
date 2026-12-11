# Independent edge rewards in the ergodic smoothed model

Fix a finite edge set $E$ and a parameter $\phi>0$. In the reward model of Loff and Skomra, the real edge rewards $(R_e)_{e\in E}$ are mutually independent, but need not be identically distributed. For every $e$, the mean $\mu_e=\mathbb E[R_e]$ lies in $[-1,1]$, the variance $\mathbb E[(R_e-\mu_e)^2]$ is at most $1/\phi^2$, and the law has a Lebesgue density bounded above by $\phi$. That is, there is a density $f_e$ with $f_e(y)\le\phi$ for every real $y$ and $\Pr(R_e\in B)=\int_B f_e(y)\,dy$ for every Borel set $B$.

The bound $[-1,1]$ is on the means, not the sampled rewards. The authors' Gaussian example takes arbitrary base rewards in $[-1,1]$ and adds independent centered Gaussian noises of common standard deviation $1/\phi$.

## Depends on

- [Independence of families of random variables](../../../Probability/foundations/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Expected value of a random variable](../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)

## Proof depends on

None.

## Sources

- Bruno Loff and Mateusz Skomra, [*Smoothed Analysis of Deterministic Discounted and Mean-Payoff Games*](https://doi.org/10.4230/LIPIcs.ICALP.2024.147), ICALP 2024, Theorems 1–2 and §2, p. 147:9 (edge laws and Gaussian example).

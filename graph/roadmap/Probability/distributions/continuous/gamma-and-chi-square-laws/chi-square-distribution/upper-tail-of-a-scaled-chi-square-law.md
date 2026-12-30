# Upper tails of a scaled chi-square law

Let $k\ge1$ be an integer, let $Z$ have the [chi-square law](chi-square-measure.md) with $k$ degrees of freedom, and let $a>0$ and $c>0$.

1. $\Pr(aZ>c)=\Pr(Z>c/a)$, and this is strictly increasing in $a$. So $\Pr(aZ>c)>\Pr(Z>c)$ for $a>1$ and $\Pr(aZ>c)<\Pr(Z>c)$ for $a<1$.
2. If real random variables $W_N$ converge in distribution to $aZ$, then $\Pr(W_N>c)\to\Pr(Z>c/a)$.

So a test that rejects for $W_N>c$, with a cutoff $c$ taken from the law of $Z$, has in the limit a rejection probability above the nominal one when $a>1$.

## Depends on

- [Chi-square distribution](chi-square-measure.md)
- [Survival function of the chi-square distribution](chi-square-survival.md)

## Proof depends on

- The gamma function is positive on $(0,\infty)$ (Mathlib, `Real.Gamma_pos_of_pos`), for the positive density in item 1
- [A chi-square law has no atoms](chi-square-measure-singleton.md), for item 2
- [Portmanteau theorem on preimages](../../../../nonparametric-survival/survival-regression-and-large-sample-theory/large-sample-inference-for-survival-estimators/tendsto-measure-real-preimage-of-tendsto.md), for item 2

## Expansion

Item 1 uses that the density of the chi-square law is positive on $(0,\infty)$. No further steps need pages.

## Sources

- P. Billingsley, *Convergence of Probability Measures*, 2nd ed., Wiley, 1999, Section 2 (not read; unverified), for convergence on sets whose boundary has probability $0$, as background.

The statement and its proof are derived here.

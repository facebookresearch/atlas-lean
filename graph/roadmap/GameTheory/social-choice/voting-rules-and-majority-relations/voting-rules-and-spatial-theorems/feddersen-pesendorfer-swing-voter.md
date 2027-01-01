# Swing voter's curse

An uninformed voter who shares the electorate's goal may strictly prefer to abstain, even when the prior favors one alternative, because her vote matters only when it can overturn the choice of informed voters.

**Setting.** There are $N+1$ voters, $N\ge 1$, choosing alternative $0$ or $1$ by plurality among votes cast, with a fair coin breaking ties (including the case of no votes). The state is $\omega\in\{0,1\}$ with $P(\omega=1)=\alpha\in[\tfrac12,1)$. All voters receive payoff $1$ if the outcome equals $\omega$ and $0$ otherwise. Each voter is informed (learns $\omega$) with probability $q\in(0,1)$ and uninformed otherwise; the $N+1$ indicators of being informed, the one of the voter considered included, are independent of each other and jointly independent of the state. Consider the strategy profile in which informed voters vote for $\omega$ and uninformed voters abstain.

**Theorem (Feddersen and Pesendorfer 1996, no-partisan case with a fixed electorate).** Given that the others follow this profile, an uninformed voter strictly prefers abstaining to voting for $0$, and strictly prefers abstaining to voting for $1$ if and only if

$$
(1-q)(2\alpha-1)\ <\ Nq(1-\alpha).
$$

Hence for every $\alpha<1$ and $q>0$ the profile is a Nash equilibrium for all large $N$, and in it uninformed voters strictly prefer to abstain, although for $\alpha>\tfrac12$ the prior favors alternative $1$.

**Proof sketch.** Let $K\sim\mathrm{Bin}(N,q)$ be the number of informed others. Abstaining yields success probability $1-\tfrac12(1-q)^N$. Voting $1$ changes the outcome only if $K=0$ (gain $\alpha-\tfrac12$) or $K=1$ with $\omega=0$ (loss $\tfrac12$), so the payoff difference is

$$
(1-q)^{N}\left(\alpha-\tfrac12\right)-Nq(1-q)^{N-1}\,\tfrac{1-\alpha}{2},
$$

whose sign gives the condition after dividing by $(1-q)^{N-1}/2>0$. Voting $0$ is no better than voting $1$, since $\alpha\ge\tfrac12$ (the two tie at $\alpha=\tfrac12$), and voting for $\omega$ is weakly dominant for informed voters.

## Depends on

None.

## Proof depends on

None.

## Sources

- Feddersen, T., Pesendorfer, W. (1996). The swing voter's curse. American Economic Review 86, 408-424 (original source; no verified link available).
- Related record by the same authors on strategic voting and information: [Convicting the Innocent: The Inferiority of Unanimous Jury Verdicts under Strategic Voting (APSR 1998)](https://doi.org/10.2307/2585926).

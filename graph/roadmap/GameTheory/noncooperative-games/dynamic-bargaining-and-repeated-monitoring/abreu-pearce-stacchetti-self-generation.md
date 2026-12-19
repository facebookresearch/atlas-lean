# Abreu–Pearce–Stacchetti self-generation theorem

In the [repeated game with imperfect public monitoring](repeated-game-with-public-monitoring.md), with finite action and signal sets and discount factor $\delta\in(0,1)$, let $B$ be the generating operator and $E_{\mathrm{pure}}(\delta)$ the set of payoff vectors of perfect public equilibria in pure public strategies.

1. (Self-generation.) Every bounded self-generating set $W\subseteq\mathbb{R}^n$ satisfies $W\subseteq E_{\mathrm{pure}}(\delta)$.

2. (Factorization.) $E_{\mathrm{pure}}(\delta)=B\bigl(E_{\mathrm{pure}}(\delta)\bigr)$. Consequently $E_{\mathrm{pure}}(\delta)$ is the largest bounded self-generating set.

3. (Compactness.) $E_{\mathrm{pure}}(\delta)$ is compact.

4. (Iteration.) Let $W_0$ be the convex hull of the set of stage payoff vectors $g(a)$, $a\in A$, and let $W_{k+1}=B(W_k)$. Then the sets $W_k$ are compact and decreasing, and their intersection is $E_{\mathrm{pure}}(\delta)$.

Equilibrium payoffs of the repeated game are therefore characterized recursively by a one-period problem in which continuation payoffs, drawn from the equilibrium set itself, provide incentives.

## Depends on

- [Repeated game with imperfect public monitoring](repeated-game-with-public-monitoring.md)

## Proof depends on

- [One-shot deviation principle for repeated games with imperfect public monitoring](one-shot-deviation-imperfect-public-monitoring.md)

## Expansion

A proof must construct, from a bounded self-generating set, a public strategy profile by choosing in each period an enforcing action profile and continuation function for the current promised payoff, verify by the one-shot deviation principle that the profile is a perfect public equilibrium with the promised payoff, and show conversely that the first-period action profile and the continuation payoffs of any perfect public equilibrium enforce its payoff on $E_{\mathrm{pure}}(\delta)$. It must then show that $B$ is monotone and maps compact sets to compact sets, that $B(W_0)\subseteq W_0$ and $E_{\mathrm{pure}}(\delta)\subseteq W_0$, and that the intersection of the decreasing sequence $W_k$ is self-generating, using compactness to pass enforcing pairs to the limit.

## Sources

- Dilip Abreu, David Pearce, and Ennio Stacchetti, "Toward a Theory of Discounted Repeated Games with Imperfect Monitoring", *Econometrica* 58(5):1041–1063, 1990, [doi:10.2307/2938299](https://doi.org/10.2307/2938299), Section 3, Theorem 1 (self-generation) and Theorem 2 (factorization); Section 4, Lemma 1 and Theorem 4 (compactness); Section 5, Theorem 5 (algorithm). They work with pure strategies and a real-valued public signal.
- George J. Mailath and Larry Samuelson, *Repeated Games and Reputations: Long-Run Relationships*, Oxford University Press, 2006, Section 7.3, Propositions 7.3.1, 7.3.2 and 7.3.3 and Corollary 7.3.1, for a finite signal set.

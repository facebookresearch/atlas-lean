# Mechanism and Nash implementation

Let $N=\{1,\dots,n\}$ be a finite set of agents, $A$ a nonempty set of alternatives, $\mathcal{D}\subseteq\mathcal{R}(A)^N$ a domain of preference profiles and $F$ a social choice correspondence on $\mathcal{D}$. A *mechanism* is a tuple $\Gamma=(M_1,\dots,M_n,g)$ of nonempty message sets $M_i$ and an outcome function $g\colon M\to A$, where $M=M_1\times\dots\times M_n$. For $m\in M$ and $m_i'\in M_i$ write $(m_i',m_{-i})$ for the message profile obtained from $m$ by replacing $m_i$ with $m_i'$. A message profile $m\in M$ is a *Nash equilibrium* of $\Gamma$ at $R\in\mathcal{D}$ if $g(m)\,R_i\,g(m_i',m_{-i})$ for every agent $i$ and every $m_i'\in M_i$; write $\mathrm{NE}(\Gamma,R)$ for the set of Nash equilibria of $\Gamma$ at $R$. The mechanism $\Gamma$ *Nash implements* $F$ if

$$g\big(\mathrm{NE}(\Gamma,R)\big)=F(R)\qquad\text{for every }R\in\mathcal{D},$$

and $F$ is *Nash implementable* if some mechanism Nash implements it.

## Remarks

The source's claims beyond the statement above. Maskin and Sjöström (2002, Section 2) define implementation for an arbitrary solution concept: a mechanism implements a social choice rule in that concept when, in every state, the set of equilibrium outcomes equals the set of optimal outcomes; they call this full implementation and contrast it with weak implementation, which asks only that equilibrium outcomes exist and be optimal. In Section 3.1 they write the Nash equilibrium condition through attainable sets: at a Nash equilibrium, every outcome an agent can reach by changing only their own message lies in that agent's lower contour set at the equilibrium outcome. Maskin (2008, footnotes 5–7) gives the same definitions of a mechanism, a Nash equilibrium and Nash implementation.

## Depends on

- [Social choice correspondence and Maskin monotonicity](social-choice-correspondence-and-maskin-monotonicity.md)

## Sources

- [Eric Maskin and Tomas Sjöström, *Implementation theory*, in K. J. Arrow, A. K. Sen and K. Suzumura (eds.), *Handbook of Social Choice and Welfare* 1, Elsevier, 2002, Chapter 5, pp. 237–288](https://iasedu2.prod.acquia-sites.com/sites/default/files/sss/papers/econpapersix.pdf), [doi:10.1016/S1574-0110(02)80009-1](https://doi.org/10.1016/S1574-0110(02)80009-1), read in the authors' final version of September 2001: Section 2 (environment, social choice rules, mechanisms and implementation in a solution concept) and Section 3.1 (attainable sets, Nash equilibrium and Nash implementation).
- Eric Maskin, *Nash Equilibrium and Welfare Optimality*, *The Review of Economic Studies* 66(1):23–38, 1999, [doi:10.1111/1467-937x.00076](https://doi.org/10.1111/1467-937x.00076) (not read; unverified).
- Eric S. Maskin, *Mechanism Design: How to Implement Social Goals*, *American Economic Review* 98(3):567–576, 2008, [doi:10.1257/aer.98.3.567](https://doi.org/10.1257/aer.98.3.567), read in the [Harvard repository copy](https://dash.harvard.edu/server/api/core/bitstreams/7312037d-f303-6bd4-e053-0100007fdf3b/content), footnotes 5–7 (mechanism, Nash equilibrium and Nash implementation).

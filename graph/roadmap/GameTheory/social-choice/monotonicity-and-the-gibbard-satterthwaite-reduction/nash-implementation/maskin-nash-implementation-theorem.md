# Maskin's Nash implementation theorem

Let $N=\{1,\dots,n\}$ be a finite set of agents, $A$ a nonempty set of alternatives, $\mathcal{D}\subseteq\mathcal{R}(A)^N$ a domain of preference profiles, and $F$ a social choice correspondence on $\mathcal{D}$.

1. **Necessity.** If $F$ is Nash implementable, then $F$ is Maskin monotonic.
2. **Sufficiency.** If $n\ge 3$ and $F$ is Maskin monotonic and satisfies no veto power, then $F$ is Nash implementable.

## Remarks

The source's claims beyond the statement above. Maskin (2008, Section IV) states part 1 as Theorem 1 and part 2 as Theorem 2, both dated to Maskin's 1977 work published in 1999, and explains why part 2 needs at least three individuals; it also observes that no veto power holds automatically, with three or more individuals, when outcomes are allocations of goods that every individual wants more of. Maskin and Sjöström (2002, Section 3.2) state the two parts as their Theorems 1 and 2, credited to Maskin (1999), and prove part 2 with a mechanism in which each agent announces an outcome, a state and an integer from $1$ to $n$; they add that monotonicity alone is not sufficient and that no veto power is not necessary for Nash implementation with $n\ge 3$.

## Expansion

1. Necessity: let $\Gamma=(M_1,\dots,M_n,g)$ implement $F$, let $a\in F(R)$, and pick $m\in\mathrm{NE}(\Gamma,R)$ with $g(m)=a$. If $L(a,R_i)\subseteq L(a,R_i')$ for every $i$, then every deviation outcome $g(m_i',m_{-i})$, which lies in $L(a,R_i)$, also lies in $L(a,R_i')$, so $m\in\mathrm{NE}(\Gamma,R')$ and $a\in F(R')$.
2. Sufficiency, construction. If $\mathcal{D}=\varnothing$, take $M_i=\{\ast\}$ for every $i$ and a constant outcome $g\equiv a_0$ for some $a_0\in A$; the implementation condition holds vacuously. Otherwise let each agent announce $m_i=(R^i,a^i,k^i)\in\mathcal{D}\times A\times\mathbb{N}$, a profile, an alternative and a positive integer. Rule 1: if all agents announce the same $(R,a,k)$ with $a\in F(R)$, the outcome is $a$. Rule 2: if all agents but one, say $j$, announce the same $(R,a,k)$ with $a\in F(R)$, the outcome is $a^j$ when $a\,R_j\,a^j$ (using the announced profile $R$) and $a$ otherwise. Rule 3: in all other cases, the outcome is $a^{i}$ for the agent $i$ announcing the largest integer, with ties broken by the smallest index.
3. Every $a\in F(R)$ is an equilibrium outcome at the true profile $R$: all agents truthfully announce $(R,a,1)$, and by Rule 2 a unilateral deviation by $j$ yields only alternatives in $L(a,R_j)$.
4. Equilibria under Rule 1 with a false announced profile $R'$ and $a\in F(R')$: no agent $j$ can obtain any $b$ with $a\,R_j'\,b$ but $b\,P_j\,a$ at the truth, so $L(a,R_j')\subseteq L(a,R_j)$ for all $j$, and Maskin monotonicity gives $a\in F(R)$.
5. Equilibria under Rules 2 or 3: with $n\ge 3$, all agents but possibly one can trigger Rule 3 and obtain any alternative, so the outcome is top-ranked by at least $n-1$ agents at the true profile, and no veto power places it in $F(R)$.

## Depends on

- [Social choice correspondence and Maskin monotonicity](social-choice-correspondence-and-maskin-monotonicity.md)
- [Mechanism and Nash implementation](mechanism-and-nash-implementation.md)

## Sources

- [Eric Maskin and Tomas Sjöström, *Implementation theory*, in K. J. Arrow, A. K. Sen and K. Suzumura (eds.), *Handbook of Social Choice and Welfare* 1, Elsevier, 2002, Chapter 5, pp. 237–288](https://iasedu2.prod.acquia-sites.com/sites/default/files/sss/papers/econpapersix.pdf), [doi:10.1016/S1574-0110(02)80009-1](https://doi.org/10.1016/S1574-0110(02)80009-1), read in the authors' final version of September 2001: Section 3.2, Theorems 1 and 2 with their proofs.
- Eric Maskin, *Nash Equilibrium and Welfare Optimality*, *The Review of Economic Studies* 66(1):23–38, 1999, [doi:10.1111/1467-937x.00076](https://doi.org/10.1111/1467-937x.00076) (not read; unverified).
- Eric S. Maskin, *Mechanism Design: How to Implement Social Goals*, *American Economic Review* 98(3):567–576, 2008, [doi:10.1257/aer.98.3.567](https://doi.org/10.1257/aer.98.3.567), read in the [Harvard repository copy](https://dash.harvard.edu/server/api/core/bitstreams/7312037d-f303-6bd4-e053-0100007fdf3b/content), Section IV, Theorems 1 and 2.

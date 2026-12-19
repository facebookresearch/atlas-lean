# Maskin's Nash implementation theorem

Let $N=\{1,\dots,n\}$ be a finite set of agents, $A$ a nonempty set of alternatives, $\mathcal{D}\subseteq\mathcal{R}(A)^N$ a domain of preference profiles, and $F$ a social choice correspondence on $\mathcal{D}$.

1. **Necessity.** If $F$ is Nash implementable, then $F$ is Maskin monotonic.
2. **Sufficiency.** If $n\ge 3$ and $F$ is Maskin monotonic and satisfies no veto power, then $F$ is Nash implementable.

## Remarks

Maskin (2008, Theorems 1 and 2) (not read; unverified) states the two parts.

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

- Eric Maskin, *Nash Equilibrium and Welfare Optimality*, *The Review of Economic Studies* 66(1):23–38, 1999, [doi:10.1111/1467-937x.00076](https://doi.org/10.1111/1467-937x.00076) (not read; unverified).
- Eric S. Maskin, *Mechanism Design: How to Implement Social Goals*, *American Economic Review* 98(3):567–576, 2008, [doi:10.1257/aer.98.3.567](https://doi.org/10.1257/aer.98.3.567), Theorems 1 and 2 (not read; unverified).

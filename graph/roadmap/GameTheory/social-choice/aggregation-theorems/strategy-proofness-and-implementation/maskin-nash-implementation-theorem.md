# Maskin's Nash Implementation Theorem

A social choice correspondence can be implemented in Nash equilibrium only if it is Maskin monotonic, and with at least three agents Maskin monotonicity together with no veto power suffices.

## Statement

Let $N=\{1,\dots,n\}$ be a finite set of agents, $A$ a nonempty set of alternatives, $\mathcal{D}\subseteq\mathcal{R}(A)^N$ a domain of preference profiles, and $F$ a social choice correspondence on $\mathcal{D}$.

1. **Necessity.** If $F$ is Nash implementable, then $F$ is Maskin monotonic.
2. **Sufficiency.** If $n\ge 3$ and $F$ is Maskin monotonic and satisfies no veto power, then $F$ is Nash implementable.

Thus, with at least three agents, Maskin monotonicity is the essential condition for a social goal to be realized as the set of Nash equilibrium outcomes of some mechanism at every preference profile; no veto power is a mild supplement that holds vacuously, for instance, in exchange economies with at least three agents and strictly monotone preferences, where no two agents share a top-ranked allocation.

## Expansion

1. Necessity: let $\Gamma=(M_1,\dots,M_n,g)$ implement $F$, let $a\in F(R)$, and pick $m\in\mathrm{NE}(\Gamma,R)$ with $g(m)=a$. If $L(a,R_i)\subseteq L(a,R_i')$ for every $i$, then every deviation outcome $g(m_i',m_{-i})$, which lies in $L(a,R_i)$, also lies in $L(a,R_i')$, so $m\in\mathrm{NE}(\Gamma,R')$ and $a\in F(R')$.
2. Sufficiency, construction: let each agent announce $m_i=(R^i,a^i,k^i)\in\mathcal{D}\times A\times\mathbb{N}$, a profile, an alternative and a positive integer. Rule 1: if all agents announce the same $(R,a,k)$ with $a\in F(R)$, the outcome is $a$. Rule 2: if all agents but one, say $j$, announce the same $(R,a,k)$ with $a\in F(R)$, the outcome is $a^j$ when $a\,R_j\,a^j$ (using the announced profile $R$) and $a$ otherwise. Rule 3: in all other cases, the outcome is $a^{i}$ for the agent $i$ announcing the largest integer, with ties broken by the smallest index.
3. Every $a\in F(R)$ is an equilibrium outcome at the true profile $R$: all agents truthfully announce $(R,a,1)$, and by Rule 2 a unilateral deviation by $j$ yields only alternatives in $L(a,R_j)$.
4. Equilibria under Rule 1 with a false announced profile $R'$ and $a\in F(R')$: no agent $j$ can obtain any $b$ with $a\,R_j'\,b$ but $b\,P_j\,a$ at the truth, so $L(a,R_j')\subseteq L(a,R_j)$ for all $j$, and Maskin monotonicity gives $a\in F(R)$.
5. Equilibria under Rules 2 or 3: with $n\ge 3$, all agents but possibly one can trigger Rule 3 and obtain any alternative, so the outcome is top-ranked by at least $n-1$ agents at the true profile, and no veto power places it in $F(R)$.

## Depends on

- [Nash Implementation and Maskin Monotonicity](nash-implementation-and-maskin-monotonicity.md)

## Proof depends on

- [Nash Implementation and Maskin Monotonicity](nash-implementation-and-maskin-monotonicity.md)

## Sources

- Eric Maskin, "Nash Equilibrium and Welfare Optimality", *The Review of Economic Studies* 66(1):23–38, 1999, [doi:10.1111/1467-937x.00076](https://doi.org/10.1111/1467-937x.00076).
- Eric Maskin and Tomas Sjöström, "Implementation Theory", in *Handbook of Social Choice and Welfare*, Vol. 1, Ch. 5, pp. 237–288, 2002, [doi:10.1016/s1574-0110(02)80009-1](https://doi.org/10.1016/s1574-0110(02)80009-1).

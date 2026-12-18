# Mechanism and Nash implementation

Let $N=\{1,\dots,n\}$ be a finite set of agents, $A$ a nonempty set of alternatives, $\mathcal{D}\subseteq\mathcal{R}(A)^N$ a domain of preference profiles and $F$ a social choice correspondence on $\mathcal{D}$. A *mechanism* is a tuple $\Gamma=(M_1,\dots,M_n,g)$ of nonempty message sets $M_i$ and an outcome function $g\colon M\to A$, where $M=M_1\times\dots\times M_n$. For $m\in M$ and $m_i'\in M_i$ write $(m_i',m_{-i})$ for the message profile obtained from $m$ by replacing $m_i$ with $m_i'$. A message profile $m\in M$ is a *Nash equilibrium* of $\Gamma$ at $R\in\mathcal{D}$ if $g(m)\,R_i\,g(m_i',m_{-i})$ for every agent $i$ and every $m_i'\in M_i$; write $\mathrm{NE}(\Gamma,R)$ for the set of Nash equilibria of $\Gamma$ at $R$. The mechanism $\Gamma$ *Nash implements* $F$ if

$$g\big(\mathrm{NE}(\Gamma,R)\big)=F(R)\qquad\text{for every }R\in\mathcal{D},$$

and $F$ is *Nash implementable* if some mechanism Nash implements it.

## Remarks

Since every $F(R)$ is nonempty, a mechanism that Nash implements $F$ has a Nash equilibrium at every profile in $\mathcal{D}$.

## Depends on

- [Social choice correspondence and Maskin monotonicity](social-choice-correspondence-and-maskin-monotonicity.md)

## Sources

- Eric Maskin, *Nash Equilibrium and Welfare Optimality*, *The Review of Economic Studies* 66(1):23–38, 1999, [doi:10.1111/1467-937x.00076](https://doi.org/10.1111/1467-937x.00076) (not read; unverified).
- Eric S. Maskin, *Mechanism Design: How to Implement Social Goals*, *American Economic Review* 98(3):567–576, 2008, [doi:10.1257/aer.98.3.567](https://doi.org/10.1257/aer.98.3.567) (not read; unverified).

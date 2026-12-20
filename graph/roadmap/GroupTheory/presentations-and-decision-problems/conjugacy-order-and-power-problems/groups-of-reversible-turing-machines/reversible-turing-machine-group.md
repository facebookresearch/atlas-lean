# Reversible Machines

Let $\Sigma$ be a finite alphabet, $Q$ a finite set of states and $\Gamma$ an additive abelian group of sites with decidable equality. A configuration $(x,q,h)$ consists of a tape $x:\Gamma\to\Sigma$, a state $q\in Q$ and a head position $h\in\Gamma$.

A map on configurations is *local* if there are fixed finite read and write windows $R,W\subseteq\Gamma$ and a rule

$$
f:\Sigma^R\times Q\longrightarrow\Sigma^W\times Q\times\Gamma
$$

that gives the map as follows. Read $p(i)=x(h+i)$ for $i\in R$. If $f(p,q)=(w,r,v)$, the next configuration is $(y,r,h+v)$, where $y(h+i)=w(i)$ for $i\in W$ and $y$ agrees with $x$ elsewhere. Both windows are relative to the old head position $h$.

The group of *reversible moving-head machines* is the subgroup of permutations of configurations for which both the permutation and its inverse are local. The two rules may use different windows. The product is composition; a machine is the permutation, not a choice of rule. If $\Sigma$ or $Q$ is empty, there are no configurations and the group is trivial.

## Sources

- [S. Barbieri, J. Kari and V. Salo, *The group of reversible Turing machines: subgroups, generators, and computability*, Forum of Mathematics, Sigma 13 (2025), e176 (Section 2.1, Definitions 2.1–2.2, pp. 6–7, and Corollary 2.6, p. 9)](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/211ADC1F9478BC66C81233336975AC7F/S2050509425101187a.pdf) for sites $\mathbb Z^d$ and positive alphabet and state sizes. The general site group and arbitrary finite types are the convention of this definition.

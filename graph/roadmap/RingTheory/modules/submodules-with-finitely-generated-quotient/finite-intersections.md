# Finite intersections preserve finitely generated quotients over a left Noetherian ring

Let $R$ be a left Noetherian ring with identity, and $M$ a left $R$-module. If $\mathcal F$ is a finite set of submodules of $M$ such that $M/N$ is finitely generated for every $N\in\mathcal F$, then

$$M\Big/\bigcap_{N\in\mathcal F}N$$

is finitely generated over $R$. The empty family is allowed: its intersection is $M$ and the resulting quotient is zero. The module $M$ itself need not be finitely generated.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Submodule.CoFG.sInf_of_finite](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Finiteness/Cofinite.lean#L111 "Submodule.CoFG.sInf_of_finite").

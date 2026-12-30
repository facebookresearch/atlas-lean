# Slutsky's theorem for joint convergence

Let $E$ and $F$ be second-countable seminormed abelian groups with their Borel
$\sigma$-algebras. On one probability space $(\Omega,P)$ let $X_i$ and $U_i$ be random
variables with values in $E$ and $F$ respectively, indexed by $i$ in a set $I$. Let $Z$ be
an $E$-valued random variable on any probability space, and fix $c\in F$. All random
variables are measurable up to null sets.

Take limits along a countably generated filter on $I$, for example along the natural
numbers tending to infinity. If $X_i$ converges in distribution to $Z$ and $U_i$ converges
in probability to $c$, meaning $P(\|U_i-c\|\geq\varepsilon)\to 0$ for each $\varepsilon>0$,
then the pairs converge in distribution:

$$(X_i,U_i)\longrightarrow (Z,c).$$

No independence is required. For the filter containing the empty set, the limit conditions
are automatic, but the measurability requirements still apply.

## Sources

- [Mathlib, joint form of Slutsky's theorem](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/ConvergenceInDistribution.lean#L308).

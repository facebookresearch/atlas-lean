# Covolume of a lattice

Let $E$ be an additive group with a norm and a measurable structure, let $L\le E$ be a $\mathbb Z$-submodule, an additive subgroup, acting on $E$ by translations, and let $\mu$ be a measure on $E$; by default $\mu$ is the volume measure of $E$. The **covolume** $\operatorname{covol}_\mu(L)$ is the real number $\mu(F)$ for a fundamental domain $F$ of this action of $L$ on $E$, and $0$ if the action has no fundamental domain. The value is the conversion to a real number of an extended nonnegative real: a measure $\infty$ becomes $0$.

## Sources

- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, `ZLattice.covolume` <https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Module/ZLattice/Covolume.lean>, defined through `addCovolume` <https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Group/FundamentalDomain.lean>.

# The algebra lift recovers the prescribed maps over the base

Let $B$ be a commutative ring with identity and let $A,S$ be commutative $B$-algebras. Fix an ideal $I$ of $S$ and assume $S$ is $I$-adically separated and complete, so $S\to\varprojlim_n S/I^n$ is bijective. For each $n\ge0$ let $h_n:A\to S/I^n$ be a $B$-algebra homomorphism. Assume that for every $m\le n$ the transition $S/I^n\to S/I^m$ carries $h_n$ to $h_m$. Write $H:A\to S$ for the lift and $q_n:S\to S/I^n$ for the quotient $B$-algebra homomorphism. For all $n\in\mathbb N$ one has

$$q_n\circ H=h_n\quad\text{as }B\text{-algebra homomorphisms } A\to S/I^n.$$

Here the $B$-algebra structure on each quotient is the one induced from $S$.

## Sources

- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [IsAdicComplete.mkₐ_comp_liftAlgHom](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/AdicCompletion/RingHom.lean#L123 "IsAdicComplete.mkₐ_comp_liftAlgHom").

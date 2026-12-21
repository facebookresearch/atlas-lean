# The symmetric difference of two elements is the least element exactly when they are equal

Let $\alpha$ be a generalized co-Heyting algebra: a lattice with join $\sqcup$, meet $\sqcap$ and a least element $\bot$, together with a difference operation $(a, b) \mapsto a \setminus b$ such that $a \setminus b \le c$ if and only if $a \le b \sqcup c$, for all $a, b, c \in \alpha$. Every [Boolean algebra](boolean-algebra.md) is one, with $a \setminus b = a \sqcap b'$. The *symmetric difference* of $a, b \in \alpha$ is $a \mathbin{\triangle} b = (a \setminus b) \sqcup (b \setminus a)$. Then, for all $a, b \in \alpha$,

$$
a \mathbin{\triangle} b = \bot \quad \text{if and only if} \quad a = b.
$$

## Sources

- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: `symmDiff_eq_bot`, https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/SymmDiff.lean#L122, stated in the section on generalized co-Heyting algebras, https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/SymmDiff.lean#L93-L95, with the symmetric difference `symmDiff`, https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/SymmDiff.lean#L68-L69, and the class `GeneralizedCoheytingAlgebra`, https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Heyting/Basic.lean#L106-L108.

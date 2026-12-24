# Membership in an indexed intersection of subalgebras

Let $R$ be a commutative semiring and $A$ a semiring, not necessarily commutative, with an $R$-algebra structure. An $R$-subalgebra of $A$ is a subsemiring containing the image of the structure map $R\to A$. Order these subalgebras by inclusion.

For any family $(S_i)_{i\in I}$ of $R$-subalgebras of $A$ and any $a\in A$,

$$
a\in\bigwedge_{i\in I}S_i\quad\Longleftrightarrow\quad
\text{for every } i\in I,\ a\in S_i.
$$

The infimum is the intersection inside $A$. For an empty index set the intersection is all of $A$.

## Sources

- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [`Algebra.mem_iInf`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Algebra/Subalgebra/Lattice.lean#L177 "Algebra.mem_iInf") for the equivalence, [`Algebra.coe_iInf`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Algebra/Subalgebra/Lattice.lean#L173 "Algebra.coe_iInf") for the underlying set and [`Subalgebra`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Algebra/Subalgebra/Basic.lean#L29 "Subalgebra") for the convention on subalgebras.

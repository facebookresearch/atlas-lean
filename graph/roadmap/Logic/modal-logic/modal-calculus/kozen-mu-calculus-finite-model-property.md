# Kozen's finite model property for the modal μ-calculus

Every satisfiable formula of the propositional modal mu-calculus has a finite model; Kozen's proof combines ordinal signatures for least fixed points with a well-quasi-order argument.

**Theorem (Kozen, 1988).** Let $\varphi$ be a formula of the propositional modal $\mu$-calculus over a finite set of actions and proposition letters, built from literals by $\wedge$, $\vee$, the modalities $\langle a \rangle$ and $[a]$, and least and greatest fixed points $\mu X.\psi$, $\nu X.\psi$ of formulas positive in $X$. If $\varphi$ is satisfiable in some Kripke structure, then $\varphi$ is satisfiable in a finite Kripke structure.

## Expansion

In an arbitrary structure a least fixed point $\mu X.\psi$ is the union of its ordinal approximants $\mu^\alpha X.\psi$, and a state may enter only at a transfinite stage: for a root with, for each $n$, a successor starting a terminating chain of length $n$, all chain states satisfy $\mu X.\Box X$ at finite stages while the root enters only at stage $\omega + 1$. So finite unfoldings do not justify a naive filtration. Kozen works with signatures, the lexicographically ordered tuples of ordinals measuring how deep each satisfied least fixed-point subformula is unfolded, and chooses successors that decrease signatures; the finite model is then extracted by a quotient argument controlled by a well-quasi-order, which Kozen identifies as the link between finite model theorems for program logics and the theory of well-quasi-orders. An alternative route uses the tree-model property and Rabin's theorem that nonempty tree automata accept regular trees.

Key unstated prerequisites needed before this node is ready for formalization:

- Ordinal approximants of least fixed points and signatures of satisfied formulas
- Well-quasi-orders and the extraction of finite models
- Tree models of the modal mu-calculus

## Depends on

- [Formulas of the modal μ-calculus](mu-formula.md)

## Proof depends on

- [The least fixed point of a monotone map on a complete lattice](../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/is-least-lfp.md)

## Sources

- D. Kozen, "A finite model theorem for the propositional μ-calculus", Studia Logica 47(3) (1988), 233–241, [doi:10.1007/BF00370554](https://doi.org/10.1007/BF00370554) (main theorem).

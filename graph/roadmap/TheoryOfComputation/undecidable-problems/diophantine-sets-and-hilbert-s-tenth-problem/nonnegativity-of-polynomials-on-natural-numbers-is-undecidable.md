# Nonnegativity of integer polynomials on the natural numbers is undecidable in bounded degree

There are natural numbers $d_0\ge1$ and $D_0$ such that for all $d\ge d_0$ and $D\ge D_0$ no algorithm decides, given a polynomial $Q\in\mathbb Z[y_1,\dots,y_d]$ of degree at most $D$ in each variable, whether

$$
Q(n_1,\dots,n_d)\ge0\qquad\text{for all }(n_1,\dots,n_d)\in\mathbb N^d .
$$

Here $0\in\mathbb N$, the number $d$ of variables and the bound $D$ are fixed, and $Q$ is given by the list of its $(D+1)^d$ integer coefficients.

## Depends on

- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Davis–Putnam–Robinson–Matiyasevich theorem](dprm-theorem.md)
- [An undecidable halting problem](../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halting.md), for a recursively enumerable set that is not decidable

## Expansion

The proof takes one polynomial $p(a,t_1,\dots,t_k)$ whose solvability in the unknowns $t$ describes an undecidable recursively enumerable set of parameters $a$, and uses the polynomials $p(a,y)^2-1$, whose degrees do not depend on $a$. An expansion fixes the encoding of polynomials by coefficient lists.

## Related results

- [Undecidability of polynomial nonnegativity on the reciprocal grid](../../../GraphTheory/extremal-graph-theory/triangle-density-and-flag-algebras/homomorphism-density-inequalities/reciprocal-grid-nonnegativity.md), where the number of variables belongs to the input
- [Strict inequality between polynomials with non-negative coefficients is Σ⁰₁-complete](../../../ComputerScience/program-logics-and-verification/termination-analysis/probabilistic-termination/strict-inequality-between-non-negative-polynomials-is-sigma01-complete.md)

## Sources

- Y. V. Matiyasevich, *Hilbert's Tenth Problem*, MIT Press, 1993: background for Diophantine representations of recursively enumerable sets with a fixed number of unknowns (not read; unverified).

The statement and its proof are derived here.

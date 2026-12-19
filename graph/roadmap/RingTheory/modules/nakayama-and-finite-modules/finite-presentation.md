# Finite presentation of a module

For a module $M$ over a commutative ring $A$ with identity, a **finite presentation** is a
sequence

$$
A^s\xrightarrow{d} A^r\xrightarrow{q} M\longrightarrow 0
$$

with $r,s$ nonnegative integers, $q$ surjective and $\operatorname{im}d=\ker q$. The module
is **finitely presented** when such a sequence exists. The $r$ coordinate vectors give
generators of $M$ and the images under $d$ of the $s$ coordinate vectors generate all
relations. No injectivity is required of $d$.

## Remarks

The definition [Module.FinitePresentation](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Module/FinitePresentation.lean#L68 "Module.FinitePresentation") allows a left module over a semiring with identity, with a
commutative additive monoid as its underlying additive structure. It asks for a finite spanning
set whose linear-combination map has finitely generated kernel. Over a ring this is the same
finite-generators-and-relations condition as the displayed exact sequence. Mathlib proves both
the [existence of a finite right exact sequence](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Module/FinitePresentation.lean#L96 "Module.FinitePresentation.exists_fin'") and the converse,
[finite presentation from a finite free cover with finitely generated kernel](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Module/FinitePresentation.lean#L130 "Module.finitePresentation_of_free_of_surjective").

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 2013 edition, Definition 5.19 and Proposition 5.20, p. 27, for presentations of modules over a commutative ring by free modules and the finite-rank condition; the semiring formulation is the formal definition. The kernel criterion for a finite free cover over a commutative ring is posed in Exercise 5.26, p. 29, and proved in its solution, p. 178.

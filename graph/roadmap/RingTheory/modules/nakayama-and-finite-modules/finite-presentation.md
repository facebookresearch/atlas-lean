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
finite-generators-and-relations condition as the displayed exact sequence.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), September 1, 2013 version, Definition 5.19 and Proposition 5.20, p. 27.

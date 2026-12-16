# The Rees module criterion for stability

Let $I$ be an ideal of a commutative Noetherian ring $A$ with identity and let
$(F_n)_{n\geq0}$ be an $I$-filtration of a finitely generated $A$-module $M$.
The Rees algebra $\mathcal R(I)$ is generated over $A$ by finitely many elements in its
degree-one part $It$. Moreover, $\mathcal R(F)$ is finitely generated as a module over
$\mathcal R(I)$ if and only if $(F_n)$ is stable.

## Depends on

- [Noetherian ring](../../../../noetherian-and-artinian-rings/noetherian-ring.md)
- [Finitely generated module](../../../../modules/finitely-generated-module.md)
- [Finitely generated algebra](../../../../algebras-and-differentials/generators-and-presentations-of-algebras/finitely-generated-algebra.md)
- [Ideal filtrations and the adic filtration](ideal-filtration.md)
- [The Rees module of an ideal filtration](rees-module.md)
- [Stable ideal filtrations](stable-filtration.md)

## Proof depends on

- [Finitely generated modules over a Noetherian ring are Noetherian](../../../../noetherian-and-artinian-rings/finitely-generated-module-noetherian.md)

## Remarks

For the equivalence alone, [finite generation of the Rees module is equivalent to stability](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Filtration.lean#L335 "Ideal.Filtration.submodule_fg_iff_stable") assumes only that each stage is finitely generated. This applies here because $M$ is finite over a Noetherian ring.

## Sources

- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, [September 3, 2012 version](https://web.mit.edu/18.705/www/12Nts.pdf), Lemma 20.17 and its proof, p. 105.

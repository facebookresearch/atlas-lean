# The adic associated graded ring is Noetherian

Let $A$ be a commutative Noetherian ring with identity and $I$ any ideal of $A$. Then the
ring associated to the $I$-adic filtration,

$$
\operatorname{gr}_I(A)=\bigoplus_{n\geq0} I^n/I^{n+1},
$$

is Noetherian. The degree-zero part is $A/I$, and multiplication on homogeneous classes is
induced by multiplication in $A$.

## Depends on

- [Noetherian ring](../../../../noetherian-and-artinian-rings/noetherian-ring.md)
- [Ideal filtrations and the adic filtration](ideal-filtration.md)

## Proof depends on

- [Hilbert basis theorem: a polynomial ring over a commutative Noetherian ring is Noetherian](../../../../noetherian-and-artinian-rings/hilbert-basis-theorem.md)
- [Finitely generated algebra](../../../../algebras-and-differentials/generators-and-presentations-of-algebras/finitely-generated-algebra.md)

## Remarks

A related statement of another form is in Mathlib: [the quotient of the Rees algebra](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/ReesAlgebra.lean#L139 "isNoetherianRing_reesAlgebra_quotient")
$\mathcal R(I)/I\mathcal R(I)$ is Noetherian when $I$ is finitely generated and $A/I$ is Noetherian.
Its degree-$n$ class is a coefficient in $I^n$ modulo $I^{n+1}$; see [the coefficient criterion for the extended ideal](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/ReesAlgebra.lean#L145 "mem_map_algebraMap_reesAlgebra_iff").

## Sources

- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, [September 3, 2012 version](https://web.mit.edu/18.705/www/12Nts.pdf), proof of Theorem 22.26, p. 121 (Noetherianity of the associated graded ring), with §20.11 and Lemma 20.12.

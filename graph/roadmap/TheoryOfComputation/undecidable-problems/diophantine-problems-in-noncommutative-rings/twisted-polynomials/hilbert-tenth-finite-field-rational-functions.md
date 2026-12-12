# Hilbert’s tenth problem over rational functions over a finite field

Let $q=p^e$ for a prime $p$ and an integer $e\geq1$, and let $F=\mathbb F_q(T)$ be the field of rational functions in one indeterminate over $\mathbb F_q$. In the language with equality, addition, multiplication and constants $0,1,T$, there is no algorithm to decide whether a given finite system of equations has a simultaneous solution in $F$. The unknowns may be rational functions, not just polynomials. This holds also in characteristic two.

## Depends on

- [The Galois field with pⁿ elements](../../../../FieldTheory/finite-fields/finite-field-existence.md)
- [Polynomials in one variable over a semiring](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Finite systems of equations in a ring with named constants](systems-of-ring-equations.md)

## Proof depends on

- [Davis–Putnam–Robinson–Matiyasevich theorem](../../diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)

The interpretations of arithmetic over rational function fields in the cited papers of Pheidas and Videla.

## Expansion

Separate the proof prerequisites for the two characteristic cases: Pheidas’s interpretation over odd-characteristic rational function fields and Videla’s characteristic-two reduction (Eggink, proof of Theorem 6.2.8).

## Sources

- A. Eggink, [*Hilbert’s Tenth Problem for some Noncommutative Rings*](https://arxiv.org/abs/2410.03485v1), arXiv:2410.03485v1, §1.1 and the proof of Theorem 6.2.8 (Pheidas for odd characteristic; Videla for characteristic two).
- A. Eggink, [*Diophantine Maps*](https://studenttheses.uu.nl/handle/20.500.12932/47603), Utrecht University master’s thesis (2024), §1.1, Theorem 5.2.12 (odd characteristic), and the proof of Theorem 7.3.7.
- T. Pheidas, [“Hilbert’s tenth problem for fields of rational functions over finite fields”](https://doi.org/10.1007/BF01239506), *Inventiones Mathematicae* 103 (1991), 1–8; C. Videla, [“Hilbert’s tenth problem for rational function fields in characteristic 2”](https://doi.org/10.2307/2160192), *Proceedings of the AMS* 120 (1994), 249–253.
- J. Koenigsmann, [“Undecidability in number theory”](https://doi.org/10.1007/978-3-642-54936-6_5), §5.2 ([arXiv:1309.0441v1](https://arxiv.org/abs/1309.0441v1)).
- The ordinary rational function field is [`RatFunc`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/RatFunc/Defs.lean#L66 "RatFunc") in pinned Mathlib.

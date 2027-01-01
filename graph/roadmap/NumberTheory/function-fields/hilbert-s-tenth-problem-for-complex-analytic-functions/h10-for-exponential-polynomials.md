# Hilbert's tenth problem is undecidable for rings of exponential polynomials

Let $\mathcal{R}$ be the ring of entire functions $\sum_j p_j e^{q_j}$ with complex polynomials $p_j, q_j$. For every subring of $\mathcal{R}$ containing the variable $z$, the integers are positive existentially interpretable over the language of rings with a constant for $z$, so Hilbert's tenth problem with coefficients in $\mathbb{Z}[z]$ is undecidable.

Let $\mathcal{R}$ be the ring of complex entire functions of one variable $z$ of the form $\sum_{j=1}^{n} p_j \exp(q_j)$ with $n \ge 1$ and $p_j, q_j \in \mathbb{C}[z]$, the *exponential polynomials* of finite order. Let $\mathcal{L}_z = \{0, 1, z, +, \times, =\}$. A *positive existential interpretation* of a structure $\mathfrak{M}_1$ in $\mathfrak{M}_2$ represents the elements of $\mathfrak{M}_1$ by tuples of $\mathfrak{M}_2$ modulo a definable equivalence, with domain, equivalence and the graphs of the operations defined by positive existential formulas; it transfers undecidability of the positive existential theory from $\mathfrak{M}_1$ to $\mathfrak{M}_2$.

**Theorem (Chompitaki–Garcia-Fritz–Pasten–Pheidas–Vidaux).**

1. Let $\mathcal{R}'$ be a subring of $\mathcal{R}$ containing the variable $z$. Then the ring $\mathbb{Z}$ is positive existentially interpretable in $\mathcal{R}'$ over $\mathcal{L}_z$. In particular, the analogue of Hilbert's tenth problem for $\mathcal{R}'$ with coefficients in $\mathbb{Z}[z]$ has a negative answer.
2. If moreover the ring of constants $\mathcal{R}' \cap \mathbb{C}$ is positive existentially definable in $\mathcal{R}'$ over $\mathcal{L}_z$, which holds in particular when $\mathcal{R}' \cap \mathbb{C} = \mathbb{C}$, then $\mathbb{Z}$ is positive existentially definable in $\mathcal{R}'$ over $\mathcal{L}_z$; in particular $\mathbb{Z}$ is positive existentially definable in $\mathcal{R}$.

Conventions: with coefficients in $\mathbb{Z}$ instead of $\mathbb{Z}[z]$ the problem for $\mathcal{R}$ is decidable, since evaluating at $z = 0$ reduces it to solvability over $\mathbb{C}$, which is decidable by Tarski's theorem. This is the first known case of a ring of entire functions of one variable strictly containing $\mathbb{C}[z]$ with a negative solution; the case of the ring of all entire functions over $\mathcal{L}_z$ remains open.

## Depends on


- [Hilbert's tenth problem over a ring](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/hilbert-s-tenth-problem-over-a-ring.md)
- [Commutative ring with identity](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Entire functions](../../../Analysis/complex-analysis/entire-functions/growth-of-entire-functions-along-continua/entire.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Exponential polynomials](../../../Analysis/complex-analysis/entire-functions/briot-bouquet-equations/is-exponential-polynomial.md)

## Proof depends on


- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)
- [A real-part bound for the exponent on the Pell curve](pell-exponential-growth-bound.md)
- [Rational relations among Pell-curve exponents come from the base polynomials](pell-exponent-rational-relations.md)
- [Functions congruent to integer polynomials form a subring](integer-polynomial-representative-ring.md)
- [Evaluation at one agrees with congruence on integer-polynomial representatives](representative-evaluation-congruence.md)

## Expansion

Theorem 1.3 identifies the solutions of $X^2-(z^2-1)Y^2=1$ over $\mathcal R$ with those over $\mathbb Z[z]$. Its proof first needs the normal form for entire solutions on the Pell curve (Theorem 2.4). The [real-part bound for the exponent on the Pell curve](pell-exponential-growth-bound.md) gives (3.1), not the full modulus estimate of Lemma 3.2: passing from the real-part bound to that estimate uses the algebroid Borel–Carathéodory inequality (Lemma 3.1). The next step uses Cauchy's estimates (Lemma 3.3) to deduce that the exponent in the normalized solution is a polynomial (Theorem 3.4). The [reduction of rational relations to the base polynomials](pell-exponent-rational-relations.md) is the quadratic step in Proposition 4.2. The full vanishing result for a polynomial exponent giving exponential-polynomial coordinates still requires Ax–Lindemann–Weierstrass (Theorem 4.1) and the reduction of the list of exponents in Proposition 4.2. The final deduction of Theorem 1.3 then expands the resulting signed integer powers of $z+w$ using $w^2=z^2-1$.

The [representative subring](integer-polynomial-representative-ring.md) contains the integer polynomials, and its evaluation at $1$ takes values in $\mathbb Z$. The [evaluation-congruence criterion](representative-evaluation-congruence.md) identifies two representatives exactly when their difference lies in $(z-1)\mathcal R'$. The restriction to representatives matters: on all of $\mathcal R$, vanishing at $1$ need not imply divisibility by $z-1$. The membership part of Lemma 5.2 still needs Theorem 1.3 and the polynomial Pell facts recalled from Denef: the integer powers of $z+w$ have coordinates in $\mathbb Z[z]$, the second coordinate of the $n$th power evaluates to $n$ at $1$, and the powers account for the polynomial solutions up to sign. These facts justify the positive existential membership test by congruence to the second coordinate of a Pell solution, using division by $z-1$ for integer polynomials that agree at $1$.

The interpretation proof uses surjectivity of evaluation and expresses equality, the constants $0$ and $1$, and the graphs of addition and multiplication through the representative domain and its evaluation relation. For a definition of the integers themselves, Theorem 1.2 intersects the domain with the definable constants. When $\mathcal R'$ contains $\mathbb C$, the proof that the constants are definable uses Picard's theorem and the genus-two curve $y^2=x^5+1$. Finally, the effective translation of positive existential sentences along the interpretation is needed to transfer the undecidability supplied by the Davis–Putnam–Robinson–Matiyasevich theorem to solvability over $\mathcal R'$ with coefficients in $\mathbb Z[z]$.

## Sources

- D. Chompitaki, N. Garcia-Fritz, H. Pasten, T. Pheidas and X. Vidaux, *The Diophantine problem for rings of exponential polynomials*, Ann. Sc. Norm. Super. Pisa Cl. Sci. (5) 23 (2022), no. 4, 1625–1636, https://doi.org/10.2422/2036-2145.202010_053, read in the copy arXiv:2004.00612v2: clauses 1 and 2 are Theorems 1.1 and 1.2 there and the statement on Pell solutions is Theorem 1.3.

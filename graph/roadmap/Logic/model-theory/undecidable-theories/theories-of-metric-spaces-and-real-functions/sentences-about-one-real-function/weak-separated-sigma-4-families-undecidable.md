# Weak separated Σ₄ sentences over analytic, polynomial and unit-interval continuous families are undecidable

Truth for every function in a family remains undecidable for weak separated $\Sigma_4$ sentences whenever the family contains all analytic functions on $\mathbb{R}$ or all polynomials on $I = [0, 1]$, and for separated $\Sigma_4$ sentences over all continuous functions on $I$.

**Theorem (Friedman and Seress).** The set of [FS sentences](fs-language-and-separated-sentences.md) $\varphi$ such that $(\forall f \in F)\,\varphi$ is true is not [decidable](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md) in each of the following cases (Cantone, Omodeo and Spartà, 2012, Section 1.2, Proposition 1.11(b)–(d), p. 326):

1. $F$ is any family of functions from $\mathbb{R}$ to $\mathbb{R}$ containing all [real-analytic](../../../../../Analysis/potential-theory/regularity-of-harmonic-functions/real-analytic-function.md) functions on $\mathbb{R}$, and $\varphi$ ranges over all weak separated $\Sigma_4$ sentences of $\mathrm{FS}$;
2. $F$ is the family of all [continuous](../../../../../Topology/topological-spaces/continuous-map.md) functions from $I = [0, 1]$ to $I$, and $\varphi$ ranges over all separated $\Sigma_4$ sentences of $\mathrm{FS}$;
3. $F$ is any family of functions from $I = [0, 1]$ to $I$ containing all real [polynomial](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md) functions mapping $I$ into $I$, and $\varphi$ ranges over all weak separated $\Sigma_4$ sentences of $\mathrm{FS}$.

## Depends on

- [First-order sentences about one real function and separated formulas](fs-language-and-separated-sentences.md)
- [Real-analytic functions on open subsets of $\mathbb{R}^n$](../../../../../Analysis/potential-theory/regularity-of-harmonic-functions/real-analytic-function.md)
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md)
- [Polynomials in one variable over a semiring](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Expansion

Cantone, Omodeo and Spartà (2012, Section 1.2, Proposition 1.11(b)–(d), p. 326) state these three cases without proof, noting only that the result for continuous functions from $\mathbb{R}$ to $\mathbb{R}$ can be generalized by much the same method, and citing Friedman and Seress (1989, Section 4, Theorem 4.2) (not read; unverified) and Friedman and Seress (1990, Section 4, Theorem 4.2) (not read; unverified). A good expansion reads those primary papers, separates independent cases if appropriate, and supplies the reductions and proofs for each family.

## Sources

- D. Cantone, E. G. Omodeo and G. T. Spartà, "Solvable (and unsolvable) cases of the decision problem for fragments of analysis", *Rendiconti dell'Istituto di Matematica dell'Università di Trieste* 44, pp. 313–348, 2012, <https://rendiconti.dmi.units.it/volumi/44/170.pdf>: Section 1.2, Proposition 1.11(b)–(d), p. 326 (the proposition title prints separated $\Pi_4$, while items (b)–(d) state separated $\Sigma_4$).
- H. Friedman and Á. Seress, "Decidability in elementary analysis. I", *Advances in Mathematics* 76(1), pp. 94–115, 1989, doi:[10.1016/0001-8708(89)90044-3](https://doi.org/10.1016/0001-8708(89)90044-3): cited by Cantone, Omodeo and Spartà (2012, p. 326) as Section 4, Theorem 4.2 (not read; unverified).
- H. Friedman and Á. Seress, "Decidability in elementary analysis. II", *Advances in Mathematics* 79(1), pp. 1–17, 1990, doi:[10.1016/0001-8708(90)90056-S](https://doi.org/10.1016/0001-8708(90)90056-S): cited by Cantone, Omodeo and Spartà (2012, p. 326) as Section 4, Theorem 4.2 (not read; unverified).

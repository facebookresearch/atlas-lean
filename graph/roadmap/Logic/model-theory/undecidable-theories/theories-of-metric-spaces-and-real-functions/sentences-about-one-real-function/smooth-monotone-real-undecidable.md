# Sentences true of every nondecreasing smooth real function with finitely many flat intervals are undecidable

For any family of functions on $\mathbb{R}$ or on $I = [0, 1]$ containing all nondecreasing $C^\infty$ functions that are constant on finitely many intervals, truth of first-order $\mathrm{FS}$ sentences is undecidable.

**Theorem (Friedman and Seress).** Let $F$ be any family of functions from $\mathbb{R}$ to $\mathbb{R}$ containing all nondecreasing monotone [$C^\infty$ functions](../../../../../Analysis/real-functions/multivariable-calculus/taylor-expansions-and-second-derivatives/taylor-s-theorem-in-several-variables/smooth-functions.md) on $\mathbb{R}$ that have an arbitrary finite number of intervals on which they are constant, or any family of functions from $I = [0, 1]$ to $I$ containing all nondecreasing monotone [$C^\infty$ functions on $I$](../../../../../Analysis/real-functions/differential-calculus/smooth-functions-and-higher-derivatives/smooth-functions-on-the-closed-unit-interval/smooth-unit-interval.md) that have an arbitrary finite number of intervals on which they are constant. Then the set of [FS sentences](fs-language-and-separated-sentences.md) $\varphi$ such that $(\forall f \in F)\,\varphi$ is true is not [decidable](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md) (Cantone, Omodeo and Spartà, 2012, Section 1.3, Proposition 1.15(b), p. 329).

## Depends on

- [First-order sentences about one real function and separated formulas](fs-language-and-separated-sentences.md)
- [Smooth Functions](../../../../../Analysis/real-functions/multivariable-calculus/taylor-expansions-and-second-derivatives/taylor-s-theorem-in-several-variables/smooth-functions.md)
- [Smooth Unit Interval](../../../../../Analysis/real-functions/differential-calculus/smooth-functions-and-higher-derivatives/smooth-functions-on-the-closed-unit-interval/smooth-unit-interval.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. Proposition 1.15 (p. 329) notes that item (b) generalizes item (a), which states the same undecidability for the family of all [continuous monotone functions from $\mathbb{R}$ to $\mathbb{R}$](continuous-monotone-real-undecidable.md) (respectively, from $I = [0, 1]$ to $I$) that are constant on an arbitrary finite number of intervals.

## Expansion

Cantone, Omodeo and Spartà (2012, Section 1.3, pp. 328–329, Proposition 1.15(b)) state this result without proof, noting only that the Turing-machine argument for continuous monotone functions on $\mathbb{R}$ can be adjusted to these families, and citing Friedman and Seress (1990, Section 1) (not read; unverified). A good expansion reads Friedman and Seress (1990, Section 1) and supplies the Turing-machine encoding and correctness proofs for nondecreasing $C^\infty$ functions with finitely many intervals of constancy on $\mathbb{R}$ and on $I$.

## Sources

- D. Cantone, E. G. Omodeo and G. T. Spartà, "Solvable (and unsolvable) cases of the decision problem for fragments of analysis", *Rendiconti dell'Istituto di Matematica dell'Università di Trieste* 44, pp. 313–348, 2012, <https://rendiconti.dmi.units.it/volumi/44/170.pdf>: Section 1.3, pp. 328–329, Proposition 1.15(a)–(b).
- H. Friedman and Á. Seress, "Decidability in elementary analysis. II", *Advances in Mathematics* 79(1), pp. 1–17, 1990, doi:[10.1016/0001-8708(90)90056-S](https://doi.org/10.1016/0001-8708(90)90056-S): cited by Cantone, Omodeo and Spartà (2012, p. 329) as Section 1 (not read; unverified).

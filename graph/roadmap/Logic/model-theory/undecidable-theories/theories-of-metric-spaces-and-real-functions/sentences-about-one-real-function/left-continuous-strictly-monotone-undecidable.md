# Sentences true of every left-continuous strictly monotone real function with finitely many discontinuities are undecidable

No algorithm decides which first-order $\mathrm{FS}$ sentences hold for every strictly monotone, left-continuous function on $\mathbb{R}$ having finitely many discontinuity points.

**Theorem (Friedman and Seress).** Let $F$ be the family of all functions from $\mathbb{R}$ to $\mathbb{R}$ that are strictly monotone, continuous on the left, and have an arbitrary finite number of discontinuity points. Then the set of [FS sentences](fs-language-and-separated-sentences.md) $\varphi$ such that $(\forall f \in F)\,\varphi$ is true is not [decidable](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md) (Cantone, Omodeo and Spartà, 2012, Section 1.3, Proposition 1.15(c), p. 329).

## Depends on

- [First-order sentences about one real function and separated formulas](fs-language-and-separated-sentences.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. Footnote 2 on p. 329 notes that Friedman and Seress (1990) does not discuss the case of functions from $I = [0, 1]$ to $I$ for item (c).

## Expansion

Cantone, Omodeo and Spartà (2012, Section 1.3, pp. 328–329, Proposition 1.15(c)) state this result without proof, noting only that the same argument applies to this family and citing Friedman and Seress (1990, Section 1) (not read; unverified). A good expansion reads Friedman and Seress (1990, Section 1) and supplies the Turing-machine encoding and correctness proof for strictly monotone, left-continuous functions on $\mathbb{R}$ with finitely many discontinuities.

## Sources

- D. Cantone, E. G. Omodeo and G. T. Spartà, "Solvable (and unsolvable) cases of the decision problem for fragments of analysis", *Rendiconti dell'Istituto di Matematica dell'Università di Trieste* 44, pp. 313–348, 2012, <https://rendiconti.dmi.units.it/volumi/44/170.pdf>: Section 1.3, pp. 328–329, Proposition 1.15(c) and footnote 2.
- H. Friedman and Á. Seress, "Decidability in elementary analysis. II", *Advances in Mathematics* 79(1), pp. 1–17, 1990, doi:[10.1016/0001-8708(90)90056-S](https://doi.org/10.1016/0001-8708(90)90056-S): cited by Cantone, Omodeo and Spartà (2012, p. 329) as Section 1 (not read; unverified).

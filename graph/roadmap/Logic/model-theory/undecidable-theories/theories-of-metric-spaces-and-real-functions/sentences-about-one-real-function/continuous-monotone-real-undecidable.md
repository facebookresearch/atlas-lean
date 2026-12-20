# Sentences true of every continuous monotone real function with finitely many flat intervals are undecidable

No algorithm decides which first-order $\mathrm{FS}$ sentences hold for every continuous monotone real function having finitely many intervals on which it is constant.

**Theorem (Friedman and Seress).** Let $F$ be the family of all [continuous](../../../../../Topology/topological-spaces/continuous-map.md) monotone functions from $\mathbb{R}$ to $\mathbb{R}$ that have an arbitrary finite number of intervals on which they are constant. Then the set of [FS sentences](fs-language-and-separated-sentences.md) $\varphi$ such that $(\forall f \in F)\,\varphi$ is true is not [decidable](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md) (Cantone, Omodeo and Spartà, 2012, Section 1.3, pp. 328–329, Proposition 1.15(a) for $\mathbb{R}$).

## Depends on

- [First-order sentences about one real function and separated formulas](fs-language-and-separated-sentences.md)
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Encoding Turing machine halting by sentences over continuous monotone real functions with finitely many flat intervals](turing-machine-encoding-continuous-monotone.md)
- [The halting problem for single-tape machines is undecidable](../../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md)
- [Decidability by multi-stack machines is closed under complement](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/not.md)
- [Decidability transfers along mapping reductions](../../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

Cantone, Omodeo and Spartà (2012, Section 1.3, p. 328) deduce this result from the Turing-machine encoding $T \mapsto \varphi(T)$ via the equivalence $(\exists f \in F)\,\varphi(T) \iff \neg(\forall f \in F)\,\neg\varphi(T)$ and the undecidability of blank-tape halting for Turing machines (citing Turing, 1936) (not read; unverified). The linked halting page states undecidability of halting for a fixed single-tape machine on varying input words rather than blank-tape halting of a given Turing machine; a complete expansion links a page for undecidability of blank-tape halting matching the Turing-machine convention fixed when the encoding lemma is expanded.

## Sources

- D. Cantone, E. G. Omodeo and G. T. Spartà, "Solvable (and unsolvable) cases of the decision problem for fragments of analysis", *Rendiconti dell'Istituto di Matematica dell'Università di Trieste* 44, pp. 313–348, 2012, <https://rendiconti.dmi.units.it/volumi/44/170.pdf>: Section 1.3, pp. 328–329, Proposition 1.15(a) (for functions from $\mathbb{R}$ to $\mathbb{R}$).
- H. Friedman and Á. Seress, "Decidability in elementary analysis. II", *Advances in Mathematics* 79(1), pp. 1–17, 1990, doi:[10.1016/0001-8708(90)90056-S](https://doi.org/10.1016/0001-8708(90)90056-S): cited by Cantone, Omodeo and Spartà (2012, p. 329) as Section 1 (not read; unverified).
- A. M. Turing, "On computable numbers, with an application to the Entscheidungsproblem", *Proceedings of the London Mathematical Society* (2) 42, pp. 230–265, 1936 (correction: 43, pp. 544–546, 1937): cited by Cantone, Omodeo and Spartà (2012, Section 1.3, p. 328) for undecidability of the halting problem (not read; unverified).

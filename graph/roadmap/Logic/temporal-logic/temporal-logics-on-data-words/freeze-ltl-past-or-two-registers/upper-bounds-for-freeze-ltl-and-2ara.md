# Upper complexity bounds for freeze LTL satisfiability and two-way register automata nonemptiness

**Theorem (Demri and Lazić, Theorem 4.2).** Under the standard effective codings of [freeze LTL sentences](freeze-ltl-over-data-words.md) and [weak register automata](two-way-alternating-register-automata.md) into $\mathbb N$:

1. Over finite data words, the satisfiability problem for $\mathrm{LTL}^{\downarrow}(\mathsf X, \mathsf X^{-1}, \mathsf U, \mathsf U^{-1})$ and the nonemptiness problem for $2\mathrm{ARA}$ belong to the arithmetical class [$\Sigma^0_1$](../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md).
2. Over infinite data words, the satisfiability problem for $\mathrm{LTL}^{\downarrow}(\mathsf X, \mathsf X^{-1}, \mathsf U, \mathsf U^{-1})$ and the nonemptiness problem for $2\mathrm{ARA}$ belong to the analytical class [$\Sigma^1_1$](../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-class-sigma-1-1.md), and the nonemptiness problem for $2\mathrm{NRA}$ belongs to the arithmetical class [$\Sigma^0_2$](../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md).

## Depends on

- [Linear temporal logic with the freeze quantifier over data words](freeze-ltl-over-data-words.md)
- [Two-way weak alternating register automata over data words](two-way-alternating-register-automata.md)
- [The arithmetical class $\Sigma_n$](../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md)
- [The analytical class Σ¹₁ and Σ¹₁-hardness under many-one reductions](../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-class-sigma-1-1.md)

## Proof depends on

- [Log-space translation from freeze LTL to weak alternating register automata](freeze-ltl-to-register-automata.md)
- [Positional determinacy and consistent signature characterization of weak games](weak-games-consistent-signature-characterization.md)
- [König's lemma for finitely branching graphs](../../../../ComputerScience/concurrent-systems-and-protocols/petri-nets/decision-procedures/konig-s-lemma-for-finitely-branching-graphs.md)
- [Σ₁ is the class of recursively enumerable predicates](../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/sigma-one-eq-re.md)
- [Recognizability transfers down many-one reductions](../../../../TheoryOfComputation/degrees-and-hierarchies/completeness-of-the-halting-set/of-many-one-reducible.md)
- [Mapping reductions are computed by multi-stack machines](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Sources

- Stéphane Demri and Ranko Lazić, "LTL with the freeze quantifier and register automata", *ACM Transactions on Computational Logic* 10(3), article 16, pp. 1–30, 2009, doi:10.1145/1507244.1507246 (not read; unverified); arXiv:cs/0610027v3 (<https://arxiv.org/abs/cs/0610027v3>, dated 3 April 2008, 29 pp., accepted April 2008): Section 4, Theorem 4.2 and its proof (p. 17).

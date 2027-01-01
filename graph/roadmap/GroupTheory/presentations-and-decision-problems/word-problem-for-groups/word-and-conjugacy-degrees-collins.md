# Word and conjugacy problems of finitely presented groups realize every pair of comparable c.e. degrees

For any computably enumerable Turing degrees $W \le_T C$ there is a finitely presented group whose word problem has degree $W$ and whose conjugacy problem has degree $C$. In particular some finitely presented group has solvable word problem and unsolvable conjugacy problem.

For a set $A \subseteq \mathbb{N}$, its *Turing degree* is its equivalence class under mutual Turing reducibility; a degree is *c.e.* if it contains a computably enumerable set. For a finitely presented group $G$, the word problem and the conjugacy problem are sets of words and pairs of words, and their degrees are defined through a computable coding of words by natural numbers.

**Theorem (Collins).** Given c.e. degrees $W$ and $C$ with $W \le_T C$, there is a finitely presented group $G$ whose word problem has degree $W$ and whose conjugacy problem has degree $C$.

Conventions: the word problem of any finitely presented group is Turing reducible to its conjugacy problem, since it is the special case with second word empty, and both are computably enumerable. The theorem says that this is the only relation between their degrees.

## Depends on

- [Solvable word problem](word-problem-solvable.md)
- [Solvable conjugacy problem for a quotient of a free group](../decision-problems-in-free-abelianized-extensions/conjugacy-problem-solvable.md)
- [Group](../../group-basics/group.md)
- [Turing degree of a predicate](../../../TheoryOfComputation/degrees-and-hierarchies/turing-degrees-and-the-turing-jump/turing-degree-of.md)
- [Turing reducibility of predicates](../../../TheoryOfComputation/degrees-and-hierarchies/turing-degrees-and-the-turing-jump/turing-reducible-pred.md)
- [Recognizability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)

## Proof depends on


- [A single marker preserves the individual Thue word problem](conjugacy-problem-for-groups/collins-marked-individual-word-problem.md)
- [Equality of special words has the degree of the Thue word problem](conjugacy-problem-for-groups/collins-marked-global-word-problem.md)

## Expansion

Start with computably enumerable sets of degrees $W$ and $C$. Shepherdson’s theorem, invoked by Collins on p. 74, supplies a finite Thue system whose word problem has degree $C$ and a distinguished word whose equality problem has degree $W$. The two marked-word equivalences of Lemma 0.1 convert these into equality tests on words containing one marker.

The remaining proof steps are Shepherdson’s degree realization and Collins’s transfer from the marked system to a finite group presentation. The transfer requires the presentation and its HNN-extension structure, the word-problem equivalence obtained by adapting the Boone or Bokut′ argument, and both directions of the conjugacy equivalence. For the conjugacy upper bound, the remaining steps include the case analysis and normalizations for weakly basic words, the reduction to the presentation with the final commutation relation removed, and the earlier decision results invoked for that presentation and the auxiliary groups. Collins uses stable-letter arguments; the text does not identify a separate amalgamated-free-product step or an application of a general theorem embedding recursively presented groups into finitely presented groups.

Once the two degrees have been realized, taking $W=0$ and $C=0'$ (the computable and halting degrees) gives a finitely presented group with decidable word problem and undecidable conjugacy problem.

## Sources

- Bjorn Poonen, *Undecidable problems: a sampler*, in: Interpreting Gödel: Critical Essays (J. Kennedy, ed.), Cambridge University Press, 2014, pp. 211–241, https://doi.org/10.1017/CBO9780511756306.015, read in the copy arXiv:1204.0299v2, where the statement is Theorem 6.1, with the explanation of degrees and reducibility after it.
- Donald J. Collins, *Representation of Turing reducibility by word and conjugacy problems in finitely presented groups*, Acta Math. 128 (1972), 73–90, https://doi.org/10.1007/BF02392160, the original source, cited beside the survey read above.

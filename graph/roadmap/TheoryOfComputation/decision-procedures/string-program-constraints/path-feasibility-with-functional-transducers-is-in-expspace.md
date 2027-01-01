# Path feasibility with functional transducers, replaceAll and reverse is in EXPSPACE

Path feasibility of loop-free string programs built from concatenation, replaceAll, reverse and functional one-way transducers, with recognisable assertions, is decidable in exponential space.

Use the fragments of [SL with one-way transducers](fragments-of-sl-with-one-way-transducers.md). Path feasibility of $\mathrm{SL}[\circ, \mathrm{replaceAll}, \mathrm{reverse}, \mathrm{FFT}]$, for programs given with their regular expressions, transducers and assertion automata written explicitly, is in [EXPSPACE](../../complexity-classes/time-and-space-complexity-classes/expspace.md).

## Remarks

The source's claims beyond the statement above. The source takes the case $f = \mathrm{replaceAll}_e$ of Lemma B.1 from the 2018 replaceAll paper [18], cited below (Appendix B, proof of Lemma B.1).

## Depends on

- [Fragments of SL with one-way transducers](fragments-of-sl-with-one-way-transducers.md)
- [Leftmost-longest replaceAll](leftmost-longest-replaceall.md)
- [The class EXPSPACE](../../complexity-classes/time-and-space-complexity-classes/expspace.md)

## Proof depends on

- [Backward propagation decides path feasibility](backward-propagation-decides-path-feasibility.md)
- [Pre-images of partial functions distribute over intersections of regular languages](pre-images-of-functions-distribute-over-intersection.md)
- [Straight-line replaceAll with regular patterns is in EXPSPACE](straight-line-replaceall-with-regular-patterns-is-in-expspace.md)
- [Savitch's theorem](../../complexity-classes/savitch.md)

## Expansion

This node still needs its proof broken down; the source proof (Section 5.1 and Appendix B) has these parts.

Fact 1 ([pre-images of partial functions distribute over intersections](pre-images-of-functions-distribute-over-intersection.md)) lets backward propagation treat each regular constraint separately, never forming products; the constraints are kept as conjunctive finite automata (Definition 5.3), a transition graph with a set of pairs of states whose languages are intersected, exponentially more succinct than the product. Lemma B.1 gives, for each operation, an algorithm in space polynomial in a bound $\ell_f$ that enumerates the disjuncts of a conjunctive representation of the pre-image of a conjunctive automaton: for reverse, the reversed automaton with the pairs swapped; for a functional transducer $T$, atoms over pairs of a state of $T$ and a state of the automaton, one for each final state of $T$, of size $|T|$ times that of the automaton; for $\mathrm{replaceAll}_e$ the source cites the 2018 paper, with a bound exponential in $|e|$. The 2018 paper represents constraints as pairs (Section 6.2) and bounds each step by the old size times $2^{O(p(|e|))}$ (Section 8, Appendix E), a different form from Lemma B.1's; an expansion should state the bound it uses and check that it gives exponential space. Concatenation is encoded by replaceAll, so it needs no separate case.

Procedure: for each assertion, guess a disjunct of its recognisable relation; for each assignment $y := f(\vec x)$ removed from the end, guess, for each conjunctive automaton constraining $y$, one disjunct of its pre-image and add the resulting assertions on $\vec x$. If no automaton constrains $y$, propagate the universal language once to enforce definedness. Along each path of the dependency graph from a variable to an input variable the assertion generates exactly one assertion on the input; there are at most exponentially many paths, so each input variable gets at most exponentially many assertions, each of at most exponential size. The nonemptiness of their intersection is decided on the fly in nondeterministic exponential space, and Savitch's theorem gives exponential space.

## Sources

- T. Chen, M. Hague, A. W. Lin, P. Rümmer and Z. Wu, "Decision procedures for path feasibility of string-manipulating programs with complex operations", Proceedings of the ACM on Programming Languages 3 (POPL), Article 49, 2019, doi:[10.1145/3290362](https://doi.org/10.1145/3290362); full version arXiv:1811.03167v1, <https://arxiv.org/abs/1811.03167v1>: Section 5.1, Proposition 5.4, and Appendix B (Lemma B.1 and the proof of Proposition 5.4), with Definition 5.3 (conjunctive finite automata) and Fact 1.
- T. Chen, Y. Chen, M. Hague, A. W. Lin and Z. Wu, "What is decidable about string constraints with the ReplaceAll function", Proceedings of the ACM on Programming Languages 2 (POPL), Article 3, 2018, doi:[10.1145/3158091](https://doi.org/10.1145/3158091); full version arXiv:1711.03363v1, <https://arxiv.org/abs/1711.03363v1>: Section 6.2 (constraints represented as pairs of a transition graph and a set of pairs of states), Section 8 and Appendix E (the size of each step).

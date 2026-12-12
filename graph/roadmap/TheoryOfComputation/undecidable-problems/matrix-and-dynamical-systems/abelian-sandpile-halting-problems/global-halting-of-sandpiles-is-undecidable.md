# Global halting of periodic-plus-finite sandpiles on ℤ³ is undecidable

No algorithm decides, given a periodic configuration of chips on $\mathbb{Z}^3$ with finitely many chips added, whether the abelian sandpile process makes infinitely many topplings in total.

**Theorem.** The p+f global halting problem for [periodic-plus-finite abelian sandpiles on ℤ³](periodic-plus-finite-abelian-sandpiles-on-z3.md), which asks of a given p+f sandpile whether the total number of topplings $\sum_{v \in \mathbb{Z}^3} N(v)$ is infinite, is undecidable.

The circuit used for vertex prediction will not do, since initialising the whole tape at once already costs infinitely many topplings; the lazy automaton is what keeps the work finite when the machine halts.

## Depends on

- [Periodic-plus-finite abelian sandpiles on ℤ³](periodic-plus-finite-abelian-sandpiles-on-z3.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [A lazy automaton that simulates a Turing machine](a-lazy-automaton-that-simulates-a-machine.md)
- [Halting of single-tape Turing machines is undecidable](../../../computability/halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md)

## Expansion

Two steps of the source are used here but not stated on pages of their own, because each is about a construction no page defines: its Section 5.2 implements a lazy automaton as a periodic fuse circuit, and shows that, unless the automaton malfunctions, finitely many *and* gates of the circuit activate exactly when the automaton halts (its Lemma 4); and the fuse circuit is then realised as a periodic-plus-finite sandpile, which halts exactly when finitely many gates fire, from which its Corollary 1 concludes that the lazy automaton halts exactly when the corresponding sandpile does. A good expansion gives the fuse circuit and its sandpile realisation a page each, and only then states those two results, with the hypotheses they need: no malfunction, and finitely many non-lazy initial squares. Both constructions are carried by the source's circuit figures, so they need the published diagrams. The malfunction hypothesis itself is discharged by the shape of the rules of its Section 6, not by the sandpile realisation.

## Sources

- H. Cairns, "Some Halting Problems for Abelian Sandpiles Are Undecidable in Dimension Three", *SIAM Journal on Discrete Mathematics* 32(4):2636–2666, 2018, doi:[10.1137/16M1091964](https://doi.org/10.1137/16M1091964); read in arXiv:1508.00161v2 ([arXiv](https://arxiv.org/abs/1508.00161v2)), whose numbering is used and whose published numbering and text were not checked: Theorem 3 with its proof, and Section 5 for the problem statement and the failure of the earlier circuit.

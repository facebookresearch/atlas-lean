# RE-completeness of Recursed crystal reachability

Deciding whether the player can reach the crystal in a given Recursed level is RE-complete: the solvable levels are recursively enumerable, and every recursively enumerable decision problem many-one reduces to crystal reachability. In particular, no algorithm decides correctly for every level whether it is solvable.

## Depends on

- [Crystal reachability in Recursed](crystal-reachability.md)
- [Recognizability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-recognizable.md)
- [m-complete for the recursively enumerable sets](../../../computability/halting-problem-and-rice-s-theorem/many-one-complete.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Solvable Recursed levels are recursively enumerable](recognizable-crystal-reachability.md)
- [Every recognizable predicate many-one reduces to the halting set](../../../degrees-and-hierarchies/completeness-of-the-halting-set/many-one-reducible-halting-set.md)
- [The halting problem for partial recursive codes is recognizable on single-tape machines](../../../equivalence-of-models/single-tape-machines-decide-the-recursive-predic/single-tape-recognizable-halting.md): with the program input fixed at $0$, one recognizer reads the encoding of the varying program code.
- [The reduction from halting to crystal reachability](halting-to-crystal.md), applied to that fixed recognizer.
- [The halting problem for single-tape machines is undecidable](../../../computability/halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md)

## Sources

- [Demaine, Kopinsky and Lynch, “Recursed Is Not Recursive: A Jarring Result,” ISAAC 2020, LIPIcs 181, article 50](https://doi.org/10.4230/LIPIcs.ISAAC.2020.50), Theorem 3.1, §3, p. 50:6; §1, pp. 50:1–50:2.
- [Many-one reducibility](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Computability/Reduce.lean#L41 "ManyOneReducible") at the pinned Mathlib revision.

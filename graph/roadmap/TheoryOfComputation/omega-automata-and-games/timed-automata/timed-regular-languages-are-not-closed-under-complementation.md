# Timed regular languages are not closed under complementation

There is a [timed regular language](timed-buchi-automata.md) whose complement, in the set of all timed words over the same
alphabet, is not timed regular. Otherwise $L(\mathcal{A}_1) \not\subseteq L(\mathcal{A}_2)$ would hold exactly when some timed Büchi
automaton $\mathcal{C}$ has $L(\mathcal{A}_1) \cap L(\mathcal{C}) \ne \emptyset$ and $L(\mathcal{A}_2) \cap L(\mathcal{C}) = \emptyset$ (closure under complement gives such a $\mathcal{C}$
when inclusion fails, and any such $\mathcal{C}$ witnesses non-inclusion); both conditions are decidable, by closure under intersection and
decidability of emptiness, so enumerating candidates $\mathcal{C}$ would make non-inclusion recursively enumerable, contradicting the
$\Pi^1_1$-hardness of inclusion.

## Depends on

- [Timed Büchi automata and timed regular languages](timed-buchi-automata.md)

## Proof depends on

- [Timed regular languages are closed under union and intersection](timed-regular-languages-are-closed-under-union-and-intersection.md)
- [Universality of timed automata is undecidable](universality-of-timed-automata-is-undecidable.md)
- [Region automaton of a timed automaton is finite](../../../Logic/temporal-logic/timed-and-infinite-state-verification/region-automaton-of-a-timed-automaton-is-finite.md)
- [Runs of a timed automaton project to region runs](../../../Logic/temporal-logic/timed-and-infinite-state-verification/runs-of-a-timed-automaton-project-to-region-runs.md)
- [Progressive region runs lift to timed runs](../../../Logic/temporal-logic/timed-and-infinite-state-verification/progressive-region-runs-lift-to-timed-runs.md)
- [Region search decides timed Büchi emptiness](../../../Logic/temporal-logic/timed-and-infinite-state-verification/region-search-decides-timed-b-chi-emptiness.md)
- [Timed Büchi emptiness is PSPACE-complete](../../../Logic/temporal-logic/timed-and-infinite-state-verification/timed-b-chi-emptiness-is-pspace-complete.md)
- [Timed automaton reachability is in PSPACE](../../../Logic/temporal-logic/timed-and-infinite-state-verification/timed-automaton-reachability-is-in-pspace.md)

## Sources

- R. Alur and D. L. Dill, "A theory of timed automata", *Theoretical Computer Science* 126(2):183–235, 1994: Theorem 5.5 and Corollary 5.6 with its proof.

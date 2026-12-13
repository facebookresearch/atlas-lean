# The universality step for nearly deterministic pushdown automata

The input to the universality test in Lemma 5.2 is a nearly deterministic pushdown automaton $A$ over a finite alphabet $\Sigma$. The test printed there is $L(A)=\Sigma^*$, where $L(A)$ is the accepted language and $\Sigma^*$ includes the empty word. The paragraph before the lemma refers to a reduction from the halting problem for Turing machines.

The proof obligation is to specify the language over which universality is tested and give a sourced hardness reduction whose output automata satisfy Definition 5.1. In particular, the reduction must account for the empty input under the source's one-letter transitions and its exactly-one-transition condition on accepting runs. If a restricted test language is used, hardness must be established for that test language.

## Depends on

- [Nearly deterministic pushdown automata](nearly-deterministic-pushdown-automata.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The halting problem for single-tape machines is undecidable](../../computability/halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md)

## Sources

- K. Chatterjee, T. A. Henzinger, R. Ibsen-Jensen and J. Otop, [“Edit Distance for Pushdown Automata,” *Logical Methods in Computer Science* 13(3:23), 2017](https://lmcs.episciences.org/3927/pdf#page=22), §2.1 and §5, Definition 5.1 and Lemma 5.2, p. 22.

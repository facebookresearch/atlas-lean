# When the language of valid accepting computations is context-free

Let $M$ be a deterministic Turing machine with one tape and one read-write head,
never writing a blank, accepting by halting and halting only after an odd number
of moves of at least three. Write $L(M)$ for its accepted input language and
$\mathrm{VALC}(M)$ for its language of [valid accepting computations](valid-accepting-computations.md).
Then $\mathrm{VALC}(M)$ is context-free if and only if $L(M)$ is finite.

## Depends on

- [Valid accepting computations of a Turing machine](valid-accepting-computations.md)
- [Context-free languages](../../../automata-and-formal-languages/context-free-grammars-and-parsing/context-free-grammars/context-free-languages.md)

## Proof depends on

- [Finite languages are context-free](../../../automata-and-formal-languages/context-free-closure-pumping-and-extensions/closure-properties-of-context-free-languages/of-finite.md)
- [Pumping lemma for context-free languages](../../../automata-and-formal-languages/context-free-closure-pumping-and-extensions/pumping-lemma-for-context-free-languages/pumping.md)

## Sources

- M. Holzer, M. Kutrib and A. Malcher, [*Multi-Head Finite Automata: Characterizations, Concepts and Open Problems*](https://arxiv.org/pdf/0906.3051v1), EPTCS 1 (2009), 93–107, p. 97, machine conventions, and p. 98, proof of Theorem 10.

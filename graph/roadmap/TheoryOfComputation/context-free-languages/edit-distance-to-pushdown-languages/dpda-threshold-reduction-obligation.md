# The reduction to threshold edit distance with a deterministic pushdown target

Given automata $A_1$ and $A_2$ and an integer $k\ge 0$, the threshold test asks whether every word in $L(A_1)$ can be changed into some word of $L(A_2)$ by at most $k$ letter insertions, deletions or substitutions. The direction is from $A_1$ to $A_2$.

Proposition 4 states that the threshold test is undecidable for a deterministic pushdown target $A_2$ and each source class $\mathcal C\in\{\mathrm{DFA},\mathrm{NFA},\mathrm{DPDA},\mathrm{PDA}\}$. Its proof treats the DFA source case. It invokes universality for nearly deterministic pushdown automata and refers to the transition-index construction in the proof of Lemma 3.8, at threshold one.

The reduction needs both directions. A proof must specify the DFA's test language and the deterministic pushdown target, and show that the universality instance is positive **if and only if** every test word is at most one edit from the target language. The finite-automaton marking lemma accounts for a substitution along an accepting run. The converse needs to recover acceptance of the **given** test word from any permitted one-edit witness, not just acceptance of the letter sequence encoded by the witness.

## Depends on

- [Directed edit distance and the automata that define the threshold test](edit-distance-between-languages.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The universality step for nearly deterministic pushdown automata](nearly-deterministic-universality-obligation.md)
- [Labeling distinguished transitions by their indices](transition-index-automaton.md)
- [Marking an accepting run by one substitution](marking-an-accepting-run.md)

## Sources

- K. Chatterjee, T. A. Henzinger, R. Ibsen-Jensen and J. Otop, [“Edit Distance for Pushdown Automata,” *Logical Methods in Computer Science* 13(3:23), 2017](https://lmcs.episciences.org/3927/pdf#page=22), Definition 2.1(1), proof of Lemma 3.8 (pp. 10–11), and Proposition 4 and its proof (p. 22).

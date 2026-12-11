# Marking an accepting run by one substitution

Let $A_N$ be a nearly deterministic finite automaton over $\Sigma$, and let $A_D$ label its distinguished transitions by fresh indices. Use the padding convention of Lemma 3.8: the input words have $\diamond\in\Sigma$ at every even position and at no odd position, with positions numbered from one.

Let $w'\in L(A_N)$, and fix an accepting run on $w'$. Write $p$ for the position at which the run takes its unique distinguished transition, and $i$ for that transition's index. Then the word obtained by substituting $i$ for the letter of $w'$ at position $p$ belongs to $L(A_D)$.

## Depends on

- [Labeling distinguished transitions by their indices](transition-index-automaton.md)
- [Word edits and accepted languages](edit-distance-between-languages.md)

## Proof depends on

None.

## Sources

- K. Chatterjee, T. A. Henzinger, R. Ibsen-Jensen and J. Otop, [“Edit Distance for Pushdown Automata,” *Logical Methods in Computer Science* 13(3:23), 2017](https://lmcs.episciences.org/3927/pdf#page=11), proof of Lemma 3.8, pp. 10–11, paragraph beginning “Finally, consider a word”. This is the implication from an accepting run to a marked word.

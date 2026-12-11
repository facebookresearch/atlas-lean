# A finite automaton for monotone closure

Let $B$ be a nondeterministic finite automaton on a finite partially ordered alphabet $A$, and let $L(B)$ be its accepted language: a word belongs to $L(B)$ when some path labelled by that word goes from a start state to an accepting state. An automaton for $L(B)^\uparrow$ can be computed in time $O(|B|\,|A|)$, where $|B|$ is the size of the automaton. Replace each transition labelled $a$ by transitions between the same states labelled by every $b\in A$ with $a\leq_A b$.

## Depends on

- [Monotone closure of a word language](monotone-closure-of-a-word-language.md)
- [The upward-closed set of letters above a letter](up-letter.md)
- [Accepted language of an encoded NFA](../../decision-procedures/encoded-finite-automata/language-2.md) (with no ε-moves here).

## Proof depends on

None.

## Sources

- Denis Kuperberg, [“Positive First-order Logic on Words and Graphs”](https://arxiv.org/pdf/2201.11619v5), *Logical Methods in Computer Science* 19(3):7 (2023), §2.2, Lemma 2.4 and its proof, p. 7:4.
- [Mathlib’s definition of the accepted language of an NFA](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Computability/NFA.lean#L251-L255).

# An alternating automaton for the intersection of nondeterministic automata

Let $\Gamma$ be a finite nonempty alphabet, and let $A_1,\ldots,A_m$ with $m\ge0$ be nondeterministic finite automata over $\Gamma$, where $A_i$ has $n_i$ states. There is an [alternating automaton](alternating-automata-on-finite-words.md) over $\Gamma$ with $1+n_1+\cdots+n_m$ states that accepts exactly the words in

$$
L(A_1)\cap\cdots\cap L(A_m),
$$

which is the set of all words for $m=0$. It can be computed from $A_1,\ldots,A_m$ in polynomial time, with $m$ part of the input.

## Depends on

- [Alternating automata on finite words](alternating-automata-on-finite-words.md)
- [Runs of alternating automata on finite words](finite-word-runs.md)
- [Nondeterministic automata on words](../../automata-and-formal-languages/regular-languages-and-finite-automata/nfa.md)

## Proof depends on

- [Runs of alternating automata on finite words](finite-word-runs.md)
- [Language of NFAFrom](language-of-nfafrom.md): a nondeterministic automaton with one initial state is an alternating one with the same states and the same language

## Expansion

Compare the construction with the one for the conjunction of alternating automata in the text cited below.

## Sources

- M. Y. Vardi, *An automata-theoretic approach to linear temporal logic*, in *Logics for Concurrency: Structure versus Automata*, Lecture Notes in Computer Science 1043, Springer, 1996, pp. 238–266; [author's posted version](https://www.cs.rice.edu/~vardi/papers/banff94rj.pdf), §2.5: background, for alternating automata on finite words.
- The statement with the number of states and its proof are derived here.

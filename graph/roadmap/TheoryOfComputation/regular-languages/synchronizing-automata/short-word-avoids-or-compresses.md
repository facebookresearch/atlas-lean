# A short word removes a target state from the image of a subset or compresses that subset

Let $Q$ be the state set of a complete deterministic finite automaton over the finite alphabet $\Sigma$, with $|Q|=n$. Take $\varnothing\ne T\subsetneq S\subseteq Q$. For $u\in\Sigma^*$, let $S\cdot u$ be the image of $S$ after reading $u$. If $T\not\subseteq S\cdot u$ for some word $u$, there is a word $v$ of length at most $n-|T|$ such that

$$
T\not\subseteq S\cdot v\qquad\text{or}\qquad |S\cdot v|<|S|.
$$

## Depends on

- [Synchronizing automata and reset words](synchronizing-automata-and-reset-words.md)

## Proof depends on

None.

## Expansion

Isolate the two linear-algebra steps in Szykuła’s proof of Lemma 2: stabilization of the spans of image vectors for words of bounded length, and the dimension bound when every generating vector has entry one at every state in $T$.

## Sources

- M. Szykuła, [“Improving the Upper Bound on the Length of the Shortest Reset Words”](https://doi.org/10.4230/LIPIcs.STACS.2018.56), *STACS 2018*, LIPIcs 96, article 56, §2, Lemma 2.
- M. V. Volkov, [“Synchronization of finite automata”](https://doi.org/10.4213/rm10005e), *Russian Mathematical Surveys* 77 (2022), 819–891, §3.3, Lemma 3.4.

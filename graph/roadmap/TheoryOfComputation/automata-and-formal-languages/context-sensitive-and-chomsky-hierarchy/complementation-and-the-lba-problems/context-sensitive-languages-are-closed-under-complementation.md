# Context-sensitive languages are closed under complementation

If $L \subseteq T^*$ is the language of a [context-sensitive grammar](../context-sensitive-grammars/is-context-sensitive.md) over a finite
terminal alphabet $T$, then so is $T^+ \setminus L$, the set of nonempty words over $T$ not in $L$; context-sensitive grammars in this sense never
generate the empty word. This settles
the second of Kuroda's problems on linear bounded automata. A language of nonempty words is context-sensitive exactly when it is accepted by a nondeterministic linear
bounded automaton, that is, nondeterministic Turing machines in linear space (Kuroda), and nondeterministic space $s(n) \ge \log n$ is closed under
complementation (Immerman; Szelepcsényi).

## Depends on

- [Context-sensitive grammar](../context-sensitive-grammars/is-context-sensitive.md)
- [Language of an unrestricted grammar](../context-sensitive-grammars/language.md)

## Proof depends on

- [Immerman-Szelepcsenyi theorem: NL = coNL](../../../complexity-classes/immerman-szelepcsenyi.md)

## Expansion

This page becomes ready once:

- Kuroda's theorem that the languages of context-sensitive grammars are exactly the languages of nondeterministic linear bounded automata, up to the empty word (proof prerequisite; not yet on the graph)
- Closure of nondeterministic space $s(n) \ge \log n$ under complementation, of which the linked page states the case $s(n) = \log n$ (proof prerequisite; not yet stated)

- Define the configuration of a Turing machine as the contents of its work tapes, the positions of its heads and its state (Immerman, 1988, p. 2, footnote 1).
- Prove that for $s(n) \ge \log n$ a nondeterministic machine of space $s(n)$ has fewer than $c^{s(n)}$ configurations of size $s(n)$, for a constant $c$ (stated without proof in Immerman, 1988, p. 2, footnote 1).
- Prove that, given a nondeterministic machine $M$ of space $s(n)$, an initial configuration START of size $s(n)$ and the exact number $N$ of configurations of size $s(n)$ reachable by $M$ from START, a nondeterministic machine of space $s(n)$ can test whether $M$ rejects (Immerman, 1988, pp. 2–3, Lemma 1 and its proof).
- Prove that, given the number $N_d$ of configurations reachable from START in at most $d$ steps, a nondeterministic machine of space $O(s(n))$ can compute $N_{d+1}$ (Immerman, 1988, p. 3, proof of Lemma 2, inductive step).
- Prove that the number $N$ of configurations reachable from START is the first $N_d$ with $N_d = N_{d+1}$ (stated without proof in Immerman, 1988, p. 3, end of the proof of Lemma 2).
- Prove that, given START, the number $N$ of configurations of size $s(n)$ reachable by $M$ from START can be computed by a nondeterministic machine of space $O(s(n))$ (Immerman, 1988, p. 3, Lemma 2 and its proof).
- Prove the linear space compression theorem: for every constant $c > 0$, a nondeterministic machine of space $c \cdot s(n)$ can be simulated by one of space $s(n)$ (used without proof in Immerman, 1988, p. 3, proof of Lemma 2, citing Hopcroft and Ullman, Theorem 12.1; named on p. 5, item 4 of the open problems).
- Prove that for $s(n) \ge \log n$ the complement of the language of a nondeterministic machine $M$ of space $s(n)$ is accepted by a nondeterministic machine of space $s(n)$ (Immerman, 1988, pp. 2–3, Theorem 1 and its proof).
- Prove that the previous step holds without assuming that $s(n)$ is space constructible (stated without proof in Immerman, 1988, pp. 3–4, Remark after Lemma 2).

## Sources

- N. Immerman, "Nondeterministic space is closed under complementation", *SIAM Journal on Computing* 17(5):935–938, 1988 (author's version): the introduction (the consequence for context-sensitive languages and Kuroda's question), the main theorem $\mathrm{NSPACE}[s(n)] = \mathrm{co\text{-}NSPACE}[s(n)]$ for $s(n) \ge \log n$, and the corollary on context-sensitive languages with its proof from Kuroda's theorem.
- N. Immerman, "Nondeterministic space is closed under complementation", *SIAM Journal on Computing* 17(5):935–938, 1988; read in the author-hosted copy <https://people.cs.umass.edu/~immerman/pub/space.pdf> (author's version, 7 pages, SHA-256 c4c9cbffb1dd4022d7f0209a78917642f3539d13ecb35ffbe0a70a8c6e65ae85). The step locators follow its page numbers.

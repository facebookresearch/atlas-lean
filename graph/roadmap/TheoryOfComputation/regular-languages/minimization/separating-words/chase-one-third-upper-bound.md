# Chase’s one-third upper bound for separating words

For every sufficiently large $n$ and every pair of distinct words $x,y\in\{0,1\}^n$, a complete deterministic finite automaton with at most $C n^{1/3}(\log n)^7$ states accepts $x$ and rejects $y$. The constant $C>0$ is independent of $n,x,y$. In worst-case notation, $S(n)=O(n^{1/3}(\log n)^7)$.

## Depends on

- [Separating two words by a finite automaton](separating-two-words-by-a-finite-automaton.md)
- [Worst-case separation of equal-length words](worst-case-separation-of-equal-length-words.md)

## Proof depends on

- [Separating words that differ near the start](separating-words-that-differ-near-the-start.md)
- [One of two binary extensions has no short period](nonperiodic-binary-extension.md)
- [The least period bounds the spacing of occurrences](spacing-of-occurrences-of-a-word.md)
- [A residue class distinguishes two separated sets](residue-counts-for-separated-sets.md)
- [A small prime distinguishes two bounded integers](small-prime-distinguishing-two-integers.md)
- [A finite automaton counts pattern occurrences in a residue class](counting-patterns-in-a-residue-class.md)

## Sources

- Z. Chase, [“Separating words and trace reconstruction”](https://doi.org/10.1145/3406325.3451118), STOC 2021, pp. 21–31; [“A new upper bound for separating words”](https://arxiv.org/abs/2007.12097v3), Theorem 1 (statement in §1 and proof in §4 of the author version).

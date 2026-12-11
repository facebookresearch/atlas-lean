# The ordered word game preserves positive sentences of bounded rank

Fix a finite partially ordered alphabet $A$, two words $u,v\in A^*$ and $n\in\mathbb N$. Duplicator wins the $n$-round ordered game on $(u,v)$ if and only if, for every $\mathrm{FO}^+$ sentence $\varphi$ with at most $n$ nested quantifiers, $u\models\varphi$ implies $v\models\varphi$. Preservation is from $u$ to $v$, not necessarily in the opposite direction.

## Depends on

- [The ordered Ehrenfeucht–Fraïssé game on two words](ordered-ehrenfeucht-fraisse-game-on-words.md)
- [Positive first-order sentences](sentence.md)
- [Satisfaction of a positive formula](realize.md)

## Proof depends on

- [The ordered word game with already played positions](mortality-reduction/ordered-word-game-with-valuations.md)

## Sources

- Denis Kuperberg, [“Positive First-order Logic on Words and Graphs”](https://arxiv.org/pdf/2201.11619v5), *Logical Methods in Computer Science* 19(3):7 (2023), §3.3, Theorem 3.7, p. 7:7; §5.2, Theorem 5.7 and its specialization to words, pp. 7:15–7:16.

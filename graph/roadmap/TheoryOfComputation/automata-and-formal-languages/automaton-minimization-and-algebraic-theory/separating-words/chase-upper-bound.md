# Chase's upper bound for worst-case word separation

Let $S(n)$ be the largest separation number over ordered pairs of distinct binary words of
length $n\ge 1$. The separation number is the fewest states of a complete deterministic finite
automaton that accepts the first word and rejects the second. There are constants $C>0$ and
$n_0\ge 2$ such that for every integer $n\ge n_0$,

$$
S(n)\le C n^{1/3}(\log n)^7,
$$

where $\log$ is the natural logarithm.

## Depends on

- [Worst-case separation of equal-length words](worst-case-separation-of-equal-length-words.md)

## Proof depends on

- [A small prime distinguishing two counts](small-distinguishing-prime.md)

## Expansion

Give separate pages to the following results:

- Chase's theorem distinguishing two distinct subsets of $\{1,\ldots,n\}$ by a residue-class
  count when the distance between distinct elements of each set is at least $n^{1/3}$.
- The state bound for counting occurrences of a substring modulo a prime when only starting
  positions in a specified residue class count.
- The existence, for words first differing sufficiently late, of a substring whose sets of
  starting positions in the two words are distinct and each have spacing at least $n^{1/3}$.
- The state bound for an early first disagreement.

## Sources

- Z. Chase, *Separating words and trace reconstruction*, STOC 2021, pp. 21–31, author version
  *A new upper bound for separating words*, arXiv:2007.12097v3, §1, Theorem 1 (p. 1), and §4
  (p. 4), Theorem 2, Lemma 4.1 and the proof of Theorem 1.

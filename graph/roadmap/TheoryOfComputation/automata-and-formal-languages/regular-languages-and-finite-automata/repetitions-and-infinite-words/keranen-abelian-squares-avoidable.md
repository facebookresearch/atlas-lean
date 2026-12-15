# Keränen's theorem: abelian squares are avoidable on four letters

There is an infinite word over a four-letter alphabet in which no factor consists of two consecutive blocks that are permutations of each other.

**Theorem (Keränen, 1992).** An *abelian square* is a nonempty word $uv$ with $|u| = |v| \ge 1$ such that $v$ is a permutation of $u$ (every letter occurs equally often in $u$ and $v$). There is an infinite word over a four-letter alphabet none of whose factors is an abelian square. (Over three letters, every sufficiently long word contains an abelian square.)

## Expansion

Keränen gives an explicit $85$-uniform morphism $g$ on $\{a, b, c, d\}$ that commutes with the cyclic permutation of letters, and proves that $g$ preserves abelian-square-freeness: if $g(w)$ contained an abelian square, then by analysing the positions of its halves relative to the blocks $g(x)$ and using Parikh-vector computations of all images and their prefixes and suffixes, one finds an abelian square in $w$. Iterating $g$ from a letter yields the infinite word. The verification of the finitely many local cases is done by computer. The three-letter statement is a finite check.

Key unstated prerequisites needed before this node is ready for formalization:

- Parikh vectors and abelian equivalence of words
- Uniform morphisms and preservation of abelian-square-freeness
- Fixed points of morphisms as infinite words

## Depends on

- [$k$-abelian square-free words](../../../../Combinatorics/combinatorics-on-words/repetitions-in-words/abelian-and-k-abelian-repetitions/is-kabelian-square-free.md)
- [Square-free infinite ternary word](../../../../Combinatorics/combinatorics-on-words/repetitions-in-words/square-free-words/is-infinite-ternary-square-free-word.md)

## Proof depends on

- [$k$-abelian square-free words](../../../../Combinatorics/combinatorics-on-words/repetitions-in-words/abelian-and-k-abelian-repetitions/is-kabelian-square-free.md)
- [Square-free infinite ternary word](../../../../Combinatorics/combinatorics-on-words/repetitions-in-words/square-free-words/is-infinite-ternary-square-free-word.md)

## Sources

- V. Keränen, "Abelian squares are avoidable on 4 letters", in *Automata, Languages and Programming* (ICALP 1992), Lecture Notes in Computer Science 623, Springer, 41–52, [https://doi.org/10.1007/3-540-55719-9_62](https://doi.org/10.1007/3-540-55719-9_62) (main theorem).

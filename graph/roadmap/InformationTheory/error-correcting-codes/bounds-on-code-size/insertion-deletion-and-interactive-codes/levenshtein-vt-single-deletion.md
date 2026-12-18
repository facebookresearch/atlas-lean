# Levenshtein single-deletion correction by Varshamov–Tenengolts codes

The Varshamov–Tenengolts codes, defined by a weighted checksum modulo n+1, correct any single deletion or insertion, and they are asymptotically optimal among single-deletion-correcting binary codes.

**Theorem (Levenshtein, 1965).** For $n \ge 1$ and $a \in \{0, 1, \ldots, n\}$ let

$$
\mathrm{VT}_a(n) = \Bigl\{x \in \{0,1\}^n : \sum_{i=1}^{n} i\, x_i \equiv a \pmod{n+1}\Bigr\}.
$$

Each $\mathrm{VT}_a(n)$ corrects one deletion: for distinct $x, y \in \mathrm{VT}_a(n)$, the sets of length-$(n-1)$ subsequences obtained by deleting one symbol from $x$ and from $y$ are disjoint (equivalently it corrects one insertion). Since the $n + 1$ classes partition $\{0,1\}^n$, $\max_a |\mathrm{VT}_a(n)| \ge 2^n/(n+1)$. Moreover, the maximum size $D_1(n)$ of a binary code of length $n$ correcting one deletion satisfies $D_1(n) \sim 2^n/n$ as $n \to \infty$, so the largest VT classes are asymptotically optimal; optimality at each finite length is not claimed.

## Expansion

Decoding: given $y \in \{0,1\}^{n-1}$ obtained from $x \in \mathrm{VT}_a(n)$ by deleting one symbol, let $w$ be the weight of $y$ and let $\Delta \in \{0, 1, \ldots, n\}$ be the representative of $a - \sum_i i\, y_i$ modulo $n + 1$. If $\Delta \le w$, a $0$ was deleted and exactly $\Delta$ ones lie to its right in $x$; otherwise a $1$ was deleted and exactly $\Delta - w - 1$ zeros lie to its left. Inserting the symbol at any position inside the run so determined gives the same word, so $x$ is determined uniquely, proving correction. For the upper bound, the deletion set of $x$ has exactly $r(x)$ elements, where $r(x)$ is the number of runs, and these sets are disjoint subsets of the $2^{n-1}$ words of length $n - 1$; codewords with $r(x) \ge n/2 - n^{2/3}$ therefore number at most $(1 + o(1))\, 2^{n}/n$, and words with fewer runs number $2^n e^{-\Omega(n^{1/3})}$.

Key unstated prerequisites needed before this node is ready for formalization:

- Varshamov–Tenengolts codes and the checksum-deficiency decoder.
- The size of the single-deletion set of a word equals its number of runs.
- Concentration of the number of runs of a uniformly random binary word.

## Depends on

- [Edit distance algorithm](../../../../ComputerScience/string-algorithms/edit-distance/edit-distance.md)

## Proof depends on

- [Edit distance algorithm](../../../../ComputerScience/string-algorithms/edit-distance/edit-distance.md)
- [Hamming bound](../hamming-sphere-packing-bound.md)

## Sources

- V. I. Levenshtein, "Binary codes capable of correcting deletions, insertions, and reversals", *Soviet Physics Doklady* 10(8) (1966), 707–710 (translated from *Doklady Akademii Nauk SSSR* 163(4) (1965), 845–848) (main theorems).
- G. M. Tenengolts, "Nonbinary codes, correcting single deletion or insertion", *IEEE Transactions on Information Theory* 30(5) (1984), 766–769, [doi:10.1109/TIT.1984.1056962](https://doi.org/10.1109/TIT.1984.1056962) (introduction, statement of the binary Varshamov–Tenengolts construction and its single-deletion correction).

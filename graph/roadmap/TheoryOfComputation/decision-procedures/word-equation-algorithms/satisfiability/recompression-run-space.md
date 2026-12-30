# Space of a successful recompression run

Let $U=V$ be a word equation with $n=|U|+|V|$ symbol occurrences and a nonerasing solution. Let $N$ be the least length of the common word among such solutions. Use `WordEqSat` with improved block compression followed in each phase by two rounds of pair compression.

There is an accepting computation that stores equations of $O(n)$ symbols and uses $O(n\log n)$ bits of space in total. For $N\ge 2$ it can be chosen to take $O(p(n)\log N)$ steps for a fixed polynomial $p$. The algorithm checks sides of length at most one directly.

The space bound uses $O(\log n)$ bits per individual letter or variable occurrence. A fresh letter need only be unused in the current equation. The auxiliary space for improved block compression is proportional to the bit size of that equation. The bound concerns the decision algorithm, not storage of the substitution guiding the choices or of the history of all replacements.

## Depends on

- [Recompression algorithm for word equations](../recompression/recompression.md)
- [Length-minimal solution of a word equation](../minimal-solutions/length-minimal-solution.md)

## Proof depends on

- [Soundness and completeness of recompression](../recompression/recompression-is-sound-and-complete.md)
- [Improved block compression in linear bit space](improved-block-compression.md)

## Expansion

Separate the storage estimate for individual letters and variable names in Lemma 9 from the bound for the whole computation at the start of §5. The comparison of the two block procedures in Lemma 18 is needed to use the same shortening choices without storing the numerical block lengths. The time estimate must concern the same accepting computation as the space estimate.

## Sources

- Artur Jeż, [*Recompression: a simple and powerful technique for word equations*](https://drops.dagstuhl.de/storage/00lipics/lipics-vol020-stacs2013/LIPIcs.STACS.2013.233/LIPIcs.STACS.2013.233.pdf), STACS 2013, §3, pp. 240–241, Algorithm 7, Theorem 10 and the discussion after Lemma 11; §4.2, p. 242, first paragraph.
- Artur Jeż, [*Recompression: a simple and powerful technique for word equations*](https://arxiv.org/abs/1203.3705v3), [author-listed manuscript of the Journal of the ACM paper](https://ii.uni.wroc.pl/~aje/#publications), arXiv:1203.3705v3 (2014), abstract; §2, pp. 5–6 (solutions and fresh letters); §3, pp. 10–12, Algorithm 7 and proof of Lemma 9; §4, pp. 17–18, Lemma 18; §5, p. 20, first paragraph.

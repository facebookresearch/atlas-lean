# Chen–Fox–Lyndon factorization theorem

Every nonempty finite word over a totally ordered alphabet factors uniquely as a lexicographically nonincreasing product of Lyndon words.

**Theorem (Chen, Fox and Lyndon, 1958).** Let $\Sigma$ be a totally ordered finite alphabet with the lexicographic order on $\Sigma^{+}$. A word $\ell \in \Sigma^{+}$ is a *Lyndon word* if it is strictly smaller than each of its proper nonempty suffixes (equivalently, primitive and minimal among its rotations). Every $w \in \Sigma^{+}$ can be written as $w = \ell_1 \ell_2 \cdots \ell_k$ with $k \ge 1$, each $\ell_i$ a Lyndon word and $\ell_1 \ge \ell_2 \ge \cdots \ge \ell_k$, and this factorization is unique.

## Expansion

Existence: start with the factorization into letters, which are Lyndon words, and repeatedly concatenate adjacent factors $\ell_i < \ell_{i+1}$, using the lemma that the product $uv$ of Lyndon words with $u < v$ is a Lyndon word; the number of factors decreases, so the process ends in a nonincreasing factorization. Uniqueness: in such a factorization $\ell_k$ is the lexicographically smallest suffix of $w$ (indeed the longest Lyndon suffix), which determines $\ell_k$ and, by induction, the rest.

Key unstated prerequisites needed before this node is ready for formalization:

- Lyndon words and their equivalent characterizations
- The lemma that $uv$ is Lyndon for Lyndon words $u < v$
- Lexicographic comparison of suffixes

## Depends on

- [Lyndon word](../../../../Combinatorics/combinatorics-on-words/finite-words/lyndon-and-primitive-words/is-lyndon-word.md)
- [Primitive word](../../../../Combinatorics/combinatorics-on-words/finite-words/lyndon-and-primitive-words/is-primitive-word.md)

## Proof depends on

- [Lyndon word](../../../../Combinatorics/combinatorics-on-words/finite-words/lyndon-and-primitive-words/is-lyndon-word.md)
- [Primitive word](../../../../Combinatorics/combinatorics-on-words/finite-words/lyndon-and-primitive-words/is-primitive-word.md)

## Sources

- K.-T. Chen, R. H. Fox and R. C. Lyndon, "Free differential calculus, IV. The quotient groups of the lower central series", *Annals of Mathematics* (2) 68 (1958), 81–95, [https://doi.org/10.2307/1970044](https://doi.org/10.2307/1970044) (unique factorization into basic commutator words).

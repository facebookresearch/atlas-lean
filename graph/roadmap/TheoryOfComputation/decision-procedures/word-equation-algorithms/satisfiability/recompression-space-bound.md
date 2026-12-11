# Recompression decides word equations in nondeterministic $O(n\log n)$ bit space

Let $U=V$ be an explicitly written word equation of length $n=|U|+|V|$, counting occurrences of letters and variables. Assume each letter or variable occurrence is encoded by a symbol identifier of $O(\log n)$ bits. A solution substitutes words for the variables, fixes each letter and makes the two sides equal. Jeż's recompression algorithm tests satisfiability nondeterministically in $O(n\log n)$ **bits** of space. Here $n$ counts symbols; it is not the bit size of the input.

In the algorithm's nonerasing convention, the occurring variables have nonempty images. For a satisfiable equation in this convention, let $N$ be the length of a shortest solution word $\sigma(U)$. For suitable nondeterministic choices the running time is polynomial in $n$ and $\log N$ (the asymptotic bound in $N$). General satisfiability allows empty images: the algorithm first guesses which variables have empty image and deletes their occurrences.

The space estimate combines two different bounds. With suitable guesses the stored equation has $O(n)$ symbols. Improved block compression uses space proportional to the *representation* of the current equation; its letters need not come from the original alphabet.

## Depends on

- [Ordinary word equation](../../string-constraints-and-word-equations/ordinary-word-equations/word-eq.md)
- [Solution of a word equation](../../string-constraints-and-word-equations/ordinary-word-equations/satisfies.md)
- [Length-minimal solution of a word equation](../minimal-solutions/length-minimal-solution.md)
- [Recompression algorithm for word equations](../recompression/recompression.md)
- [Nondeterministic space classes](../../../complexity-classes/time-and-space-complexity-classes/nspace.md)

## Proof depends on

- [Satisfiability reduces to nonerasing satisfiability](../exists-satisfies-iff-erase-vars.md)
- [Soundness, completeness and linear stored equation length for basic recompression](../recompression/recompression-is-sound-and-complete.md)
- [Improved block compression uses space proportional to the current equation](improved-block-compression.md)

## Sources

- Artur Jeż, [Recompression: a simple and powerful technique for word equations](https://doi.org/10.1145/2743014), *Journal of the ACM* 63(1), Article 4 (2016); [arXiv:1203.3705v3](https://arxiv.org/abs/1203.3705v3), abstract and §1, “Results”; §2 for the nonerasing convention; §3, Theorem 1 for the basic algorithm and the proof of Lemma 9 for the bit cost of letter and variable identifiers; §4, Lemma 18 and the opening of §5 for the improved bit bound.

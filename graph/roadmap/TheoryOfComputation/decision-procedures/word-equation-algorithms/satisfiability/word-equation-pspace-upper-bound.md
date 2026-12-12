# Word equation satisfiability is in deterministic polynomial space

Given a word equation $U=V$ over letters and variables, one can decide in deterministic polynomial space whether there is a substitution $\sigma$ with $\sigma(U)=\sigma(V)$. The two sides are written explicitly, with the same symbol encoded the same way at each occurrence. Space is measured in the bit length of this input. The substitution fixes the letters and assigns each variable a word over the alphabet, possibly the empty word.

Plandowski gave the first polynomial-space algorithm. Jeż gives a recompression algorithm with a nondeterministic space bound; the relevant class equality is $\mathrm{NPSPACE}=\mathrm{PSPACE}$.

## Depends on

- [Ordinary word equation](../../string-constraints-and-word-equations/ordinary-word-equations/word-eq.md)
- [Solution of a word equation](../../string-constraints-and-word-equations/ordinary-word-equations/satisfies.md)
- [Polynomial space for decision problems](../../../complexity-classes/time-and-space-complexity-classes/pspace.md)

## Proof depends on

- [Nondeterministic bit-space bound for word equation satisfiability](recompression-space-bound.md)
- [Savitch's theorem: NPSPACE = PSPACE](../../../complexity-classes/savitch.md)

## Sources

- Artur Jeż, [Recompression: a simple and powerful technique for word equations](https://doi.org/10.1145/2743014), *Journal of the ACM* 63(1), Article 4 (2016); [arXiv:1203.3705v3](https://arxiv.org/abs/1203.3705v3), §1 for Plandowski's bound and the recompression bound, §2 for empty variable images, and §7, proof of Lemma 34, for the PSPACE satisfiability test and the equality of space classes.
- W. Plandowski, “Satisfiability of Word Equations with Constants Is in PSPACE,” *Journal of the ACM* 51 (2004), 483–496.

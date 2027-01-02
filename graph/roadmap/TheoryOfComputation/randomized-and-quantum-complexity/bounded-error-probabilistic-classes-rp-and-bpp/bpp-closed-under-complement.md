# BPP is closed under complement

Let $L$ be a decision problem on bitstrings and let $L^c$ accept exactly the strings that $L$ rejects.
Then $L$ belongs to bounded-error probabilistic polynomial time ($\mathsf{BPP}$) if and only if $L^c$ does.
Equivalently, $\mathsf{BPP} = \mathsf{coBPP}$, where $\mathsf{coBPP}$ consists of the problems whose complements lie in $\mathsf{BPP}$.

## Depends on

- [Decision problems](../../complexity-classes/the-classes-p-np-and-conp/decision-problem.md)
- [BPP](../../complexity-classes/time-and-space-complexity-classes/bpp.md)

## Proof depends on

- [BPP](../../complexity-classes/time-and-space-complexity-classes/bpp.md)
- [Polynomial-time computable functions](../../complexity-classes/the-classes-p-np-and-conp/is-poly-time.md)
- [Polynomial-time functions are closed under composition](../../turing-machines/multi-tape-and-multi-stack/composition-of-multi-stack-machines/comp-2.md)
- [Wrapping a bit in a list takes polynomial time](../../complexity-classes/the-classes-p-np-and-conp/boolean-closure-of-canonical-p/is-poly-time-singleton.md)
- [Duplicating a bit list takes polynomial time](../../complexity-classes/the-classes-p-np-and-conp/boolean-closure-of-canonical-p/is-poly-time-dup.md)
- [Combining the heads of a pair takes polynomial time](../../complexity-classes/the-classes-p-np-and-conp/boolean-closure-of-canonical-p/is-poly-time-heads.md)

## Expansion

This page becomes ready once:

- The statement is checked against Arora and Barak's book, and the citation below gives its exact locator there (source check; the book has not been read)

## Sources

- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press, 2009, <https://doi.org/10.1017/CBO9780511804090>.

# What one more citation can change

Adding one eligible citation link cannot lower the ordinary h-index of a fixed corpus. It need not raise it, either: the new link matters only if enough works clear the next threshold.

Use the [ordinary corpus h-index](corpus-h-index.md) of the [distinct citing-work counts](citation-counts.md).

**Theorem.** Keep the target corpus, eligible sources, window, work identities and unit-per-distinct-pair rule fixed. If an eligible pair $(s,p)$ is added to $E$ and no pair is removed, then the new corpus h-index is at least the old one.

## Proof

Write $h$ for the old index. At least $h$ distinct targets had count at least $h$. Inserting a previously absent pair increases the count at its target by one and leaves every other count unchanged. All the same witnesses still qualify at threshold $h$, so the maximum qualifying threshold cannot decrease. For a repeated pair the set and every count are unchanged. The witness argument includes $h=0$. The same reasoning works for any pointwise increase of a finite family of counts; the [finite-family monotonicity result](https://github.com/facebookresearch/atlas-lean/blob/1c499a784ddb1e3320189c2d79b728c265d9163d/MathlibExt/Combinatorics/SimpleGraph/HIndexCoreness.lean#L96-L101) is that general step. The distinct-pair policy is what makes a new reference satisfy its hypothesis.

## Reproduce it from the reference lists

The two corpora below consist of **different** sets of four invented target works. The letters A, B, C and D are local labels within each column. U, V, W and X are distinct eligible citing works outside both corpora. The table lists every admitted target for each source; a dash denotes an empty list. D belongs to each corpus even though nobody cites it.

| Citing work | Corpus I targets | Corpus II targets |
| --- | --- | --- |
| U | A, B, C | A, B, C |
| V | A, B, C | A, B, C |
| W | A, B | A |
| X | — | A |

Count down each column in target order A, B, C, D. The vectors are **(3, 3, 2, 0)** and **(4, 2, 2, 0)**. Both sum to eight, so both have mean two citations per target. Each has at least two targets with two citations, but fewer than three with three citations. Both therefore have **h-index 2**, despite their different distributions.

In corpus I, adding W's reference to C gives **(3, 3, 3, 0)** and raises the index from **2 to 3**. Instead, starting from the original corpus I, adding X's reference to A gives **(4, 3, 2, 0)** and leaves it at **2**. One extra copy of U's existing reference to A changes no count at all.

## Depends on

- [Distinct citing-work count](citation-counts.md)
- [Corpus h-index](corpus-h-index.md)

## Proof depends on

- [Distinct citing-work count](citation-counts.md)
- [Corpus h-index](corpus-h-index.md)

## Sources

- J. E. Hirsch, [*An index to quantify an individual's scientific research output*](https://pmc.ncbi.nlm.nih.gov/articles/PMC1283832/), p. 16569, definition paragraph and discussion before Eq. (1). Here the list of papers belongs to a corpus, not a person.
- A. Quesada, [*Monotonicity and the Hirsch index*](https://sci2s.ugr.es/sites/default/files/files/TematicWebSites/hindex/Quesada2009.pdf), §2, Definition 2.2 and axiom A2, and §3, Theorem 3.1. Inserting a distinct edge is the fixed-corpus application of monotonicity in the citation counts. The two distributions above are illustrative, not observations from either paper.

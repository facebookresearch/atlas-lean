# A free-group identity has a nonexpanding adjacent pair

Let $u_1,\ldots,u_n$ be elements of a free group, with $n>1$ and $u_1\cdots u_n=1$. Write $|u|$ for the length of the reduced word representing $u$. Then there is an index $k<n$ such that

$$
|u_k u_{k+1}|\leq \max\bigl(|u_k|,|u_{k+1}|\bigr).
$$

## Depends on

- [Free group](../../../../GroupTheory/free-groups/free-group.md)
- [Reduced-word normal form of an element of a free group](../../../../GroupTheory/free-groups/reduced-words-and-normal-forms/normal-form-for-free-groups.md)

## Proof depends on

- [Reduced-word normal form of an element of a free group](../../../../GroupTheory/free-groups/reduced-words-and-normal-forms/normal-form-for-free-groups.md)

## Proof sketch

Pentus's Lemma 6 shows that $|uv|>|v|$ implies $|uvw|>|vw|$. Lemma 7 applies this observation in both directions: if $|uv|$ exceeds both $|u|$ and $|v|$, and $|vw|$ exceeds both $|v|$ and $|w|$, then $|uvw|$ exceeds both $|u|$ and $|vw|$. For the stated result, induct on $n$. If neither of the last two adjacent products is nonexpanding, Lemma 7 lets one replace the final two factors by their product and apply the induction hypothesis; the new final pair cannot be the pair supplied by that hypothesis, so an earlier adjacent pair has the required bound.

## Sources

- M. Pentus, "Lambek grammars are context free", in *Proceedings of the Eighth Annual IEEE Symposium on Logic in Computer Science (LICS 1993)*, IEEE, 1993, 429–433, [doi:10.1109/LICS.1993.287565](https://doi.org/10.1109/LICS.1993.287565). Section 3, Lemmas 6–8 and their proofs, p. 432.

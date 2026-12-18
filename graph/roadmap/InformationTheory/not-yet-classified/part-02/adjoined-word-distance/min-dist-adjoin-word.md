# Distance of a one-word extension

Let $C$ be a linear code over a field $F$ with
decidable equality, on a finite set of coordinates. Assume $v\notin C$. In the code spanned
by $C$ and $v$, the minimum distance is the smaller of $d(C)$ and the least Hamming distance
from $v$ to a word in $C$. Hamming distance counts unequal coordinates; $d(C)$ is infinite
if $C$ has only its zero word.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §23.5, Lemma 23.5.2(i), p. 445, for the decoding reduction by row augmentation. This identity gives the exact distance when the additional row is independent.

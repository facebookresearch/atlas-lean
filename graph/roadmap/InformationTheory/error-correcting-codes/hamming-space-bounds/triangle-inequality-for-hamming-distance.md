# Triangle inequality for Hamming distance

Let $I$ be a finite set of positions. At each $i\in I$ let $A_i$ be a
set of symbols with decidable equality. A word $x$ chooses a symbol
$x_i\in A_i$ at every position. For two such words write

$$
d_H(x,y)=\bigl|\{i\in I:x_i\ne y_i\}\bigr|.
$$

For all words $x,y,z$,

$$
d_H(x,z)\le d_H(x,y)+d_H(y,z).
$$

If $I$ is empty, the only word is empty and all three distances are zero.
If some $A_i$ is empty, there are no words.

## Sources

- Mathlib, [`hammingDist_triangle`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/InformationTheory/Hamming.lean#L59-L65), with the [definition of Hamming distance](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/InformationTheory/Hamming.lean#L37-L41).

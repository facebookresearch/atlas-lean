# Words with prescribed reduced prefix lengths

Let $d\ge 1$ and $n\ge 0$ be integers. Consider all words $w$ of length $n$ in $d$ generators and their formal inverses, with no restriction on adjacent letters. For $0\le i\le n$, let $L_i(w)$ be the [length](../../free-groups/reduced-word-length-in-a-free-group/counting-letters.md) of the [reduced form](../../free-groups/reduced-words-and-normal-forms/normal-form-for-free-groups.md) of the first $i$ letters in the [free group](../../free-groups/free-group.md) $F_d$.

Fix nonnegative integers $h_0,\ldots,h_n$. The number of words with $L_i(w)=h_i$ for every $i$ is zero unless $h_0=0$ and $|h_{i+1}-h_i|=1$ for every $0\le i<n$. When these conditions hold, let $u$ count the rises $h_{i+1}=h_i+1$ and let $r$ count those rises starting at $h_i=0$. The number of words is exactly

$$
(2d)^r(2d-1)^{u-r}.
$$

For $n=0$ the profile $(0)$ occurs once, for the empty word.

## Depends on

- [Free group](../../free-groups/free-group.md)
- [Reduced-word normal form of an element of a free group](../../free-groups/reduced-words-and-normal-forms/normal-form-for-free-groups.md)
- [Counting letters in the reduced representative](../../free-groups/reduced-word-length-in-a-free-group/counting-letters.md)

## Proof depends on

- [Reduced-word normal form of an element of a free group](../../free-groups/reduced-words-and-normal-forms/normal-form-for-free-groups.md): $L_i(w)$ is the length of the reduced word $\operatorname{toWord}$ of the product of the first $i$ letters.
- Multiplying words in the free group concatenates them (Mathlib, `FreeGroup.mul_mk`), so the product of the first $i+1$ letters is the product of the first $i$ times the next letter.
- The reduced word of $g\cdot x$ for one letter $x$: it drops the last letter of $\operatorname{toWord}(g)$ when that letter is $x^{-1}$, and appends $x$ otherwise (Mathlib, `FreeGroup.toWord_mul_mk_eq`); the lengths are $h-1$ and $h+1$ (Lean core, `List.length_dropLast`, `List.length_concat`).
- [Counting a finite Cartesian product](../../../SetTheory/finite-sets/cardinality-of-finite-sets/counting-a-finite-cartesian-product/counting-a-finite-cartesian-product.md): the $2d$ signed letters are the pairs of a generator and a sign, $d\cdot2$ of them.
- Excluding the unique cancelling letter leaves $2d-1$ choices (Mathlib, `Finset.card_erase_of_mem`).
- A nonempty word is its prefix followed by its last letter, and conversely (Mathlib and Lean core, `List.dropLast_append_getLast`, `List.dropLast_concat`, `List.getLast_concat'`), so the words of length $n+1$ split by their prefix of length $n$.
- [Cardinality of a finite tagged union](../../../SetTheory/finite-sets/cardinality-of-finite-sets/cardinality-of-a-tagged-union.md): the number of words with a given profile is the sum, over the prefixes, of the number of admissible last letters; each summand is the same constant, which the sum evaluates (Mathlib, `Finset.sum_const`).

## Expansion

- Formalize the statement, derived here.

## Sources

- For the signed-word and length conventions only: Mathlib, [`FreeGroup.mk`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/FreeGroup/Basic.lean#L468) and [`FreeGroup.norm`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/FreeGroup/Reduce.lean#L442). The profile count is derived here.

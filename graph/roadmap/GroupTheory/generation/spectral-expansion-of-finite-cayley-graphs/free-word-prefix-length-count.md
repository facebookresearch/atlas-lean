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

- [Two reductions have a common continuation](../../free-groups/confluence-of-free-group-word-reduction/common-continuation.md)

## Expansion

- The number of one-letter extensions of a word of given reduced length for each possible new reduced length.

## Sources

- For the signed-word and length conventions only: Mathlib, [`FreeGroup.mk`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/FreeGroup/Basic.lean#L468) and [`FreeGroup.norm`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/FreeGroup/Reduce.lean#L442). The profile count is derived here.

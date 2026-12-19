# Generalized Post correspondence problem for a group

Fix a [group](../../../group-basics/group.md) $G$, a nonnegative integer $k$ and an interpretation $A:\{1,\ldots,k\}\to G$ of the input letters. Its image need not generate $G$. An [instance](instance.md) comprises $n\ge1$ pairs of signed words and four more signed words, all over those $k$ input letters. Evaluate them in $G$ by interpreting the letters by $A$ and the inverse letters by their inverses. Write the resulting pairs as $(g_i,h_i)$ and the four constants as $a_1,b_1,a_2,b_2$.

The instance is a *yes* instance if there is a word $w$ in the free group on $n$ letters such that

$$
a_1\,w(g_1,\ldots,g_n)\,b_1 = a_2\,w(h_1,\ldots,h_n)\,b_2.
$$

The witness $w$ may contain inverses or be the empty word. The source uses a finite generating alphabet for the usual decision problem; the predicate itself accepts any interpretation.

## Related topics

- [$\mathrm{GPCP}_m(G)$](gpcp-at-most.md) restricts the number of pairs to at most $m$, still requiring a nonempty sequence.
- The [normalization by fixed templates](gpcp-linear-time-equivalent-restricted.md) is a wanted statement for a generating alphabet. The target requires the three constant words for $b_1,a_2,b_2$ to be empty, not merely to evaluate to $1$. Its cost bound counts atomic group operations, not the time to write expanded signed words. The source calls its result a linear-time equivalence.
- For a finitely generated subgroup of a finitely generated group, decidability of the ambient group's GPCP implies decidability for the subgroup: translate each subgroup generator to a fixed word in the ambient generators. A candidate witness gives an equality in the subgroup exactly when it gives that equality in the ambient group. This is the transfer used in the undecidability argument and is separate from the Lean definition.

## Sources

- A. Myasnikov, A. Nikolaev and A. Ushakov, "The Post correspondence problem in groups", Journal of Group Theory 17 (2014), no. 6, 991–1008, https://doi.org/10.1515/jgth-2014-0022; locators follow arXiv:1310.5246v2 (Section 2.2 of arXiv:1310.5246v2, definition of $\mathrm{PCP}$ and $\mathrm{GPCP}$ in groups, with Lemmas 2.1 and 2.2 following it).

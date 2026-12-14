# The Post correspondence problem reduces to white-bordered generalized Wang tilings

Given an instance $I$ of the Post correspondence problem, one can compute a finite set $\mathcal W_I$ of [generalized Wang tiles](generalized-wang-tiles.md) such that $\mathcal W_I$ tiles a white-bordered rectangle if and only if $I$ has a solution.

For pairs of words $j_t=x_1\cdots x_r$ and $k_t=y_1\cdots y_s$, the source proposes horizontal tiles whose lower and upper colors spell the two words, tagging the first letter with $t$. Transmitter tiles move the tags until the two rows align, and eight border tiles are intended to be the only tiles with white edges. A correspondence solution with nonempty words gives the intended white-bordered tiling.

## Depends on

- [The Post correspondence problem](../../post-correspondence-problem/pcp.md)
- [Generalized Wang tiles](generalized-wang-tiles.md)

## Proof depends on

None.

## Expansion

As printed in the cited manuscript, the four corner tiles match on the interior colors $T$, $L$, $R$ and $B$ while leaving a white exterior, so they close around an empty interior as a white-bordered $2\times2$ rectangle; the side tiles extend such empty frames. [Issue #52860](https://github.com/facebookresearch/atlas-lean/issues/52860) records the derivation and the source versions checked. A complete construction must replace or constrain the border tiles so that every white-bordered rectangle contains a nonempty interior encoding a nonempty index sequence. It must also handle instances containing empty words, either by first reducing to [instances with nonempty words](../../post-correspondence-problem/nonempty-words.md) or by an explicit preprocessing step. The converse must then decode every permitted rectangle to a genuine PCP solution.

## Sources

- Jed Yang, "Rectangular tileability and complementary tileability are undecidable", *European Journal of Combinatorics* 41, 2014, pp. 20–34, doi:[10.1016/j.ejc.2014.03.008](https://doi.org/10.1016/j.ejc.2014.03.008); Lemma 3.2 and its proof in Section 3 of arXiv:1212.3380v1 ([arXiv](https://arxiv.org/abs/1212.3380v1)).

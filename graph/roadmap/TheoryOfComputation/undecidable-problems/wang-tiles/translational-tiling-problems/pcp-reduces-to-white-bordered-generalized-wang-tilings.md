# Post correspondence reduces to white-bordered generalized Wang tilings

Given an instance $I$ of the Post correspondence problem, one can compute a finite set $\mathcal W_I$ of [generalized Wang tiles](tileability-by-rectangles-polyominoes-and-wang-tiles-is-linearly-equivalent.md) such that $\mathcal W_I$ tiles a nonempty rectangle whose entire exterior boundary has one distinguished white color if and only if $I$ has a solution.

For pairs of words $j_t=x_1\cdots x_r$ and $k_t=y_1\cdots y_s$, the construction makes horizontal tiles whose lower and upper colors spell the two words, tagging the first letter with $t$. Transmitter tiles move the tags until the two rows align, and eight border tiles are the only tiles with white edges. A correspondence solution builds a white-bordered rectangle. Conversely, in a smallest such rectangle the border tiles occur only on its boundary, the first and last interior rows determine the same index sequence, and the transmitter colors force the two concatenated words to agree.

## Depends on

- [The Post correspondence problem](../../post-correspondence-problem/pcp.md)
- [Tileability by rectangles, polyominoes and Wang tiles is linearly equivalent](tileability-by-rectangles-polyominoes-and-wang-tiles-is-linearly-equivalent.md)

## Proof depends on

None.

## Sources

- Jed Yang, "Rectangular tileability and complementary tileability are undecidable", *European Journal of Combinatorics* 41, 2014, pp. 20–34, doi:[10.1016/j.ejc.2014.03.008](https://doi.org/10.1016/j.ejc.2014.03.008); Lemma 3.2 and its proof in Section 3 of arXiv:1212.3380v1 ([arXiv](https://arxiv.org/abs/1212.3380v1)).

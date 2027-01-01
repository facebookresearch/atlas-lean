# Harmonic palindrome contraction and list moments

There exist positive $c,C,\zeta,c_{\rm tail},c_1,c_2$, a real $0<\delta<1$, and a positive integer $p_0$ with the following properties.

For every relabelled Specht space with $k>0$, writing $L=L(N,k)$,

$$
\|K\|\le e^{-cL},\quad
\|K\|\le e^{CL}D_{\rm tail}^{-\zeta},\quad
\|T\|\le e^{-c_{\rm tail}(L+\log D_{\rm tail})},\quad
\|K\|\le e^{-c_1 L}D^{-c_2}.
$$

The bound for $T$ holds in either orientation. For all $1\le j\le N$, each coordinate order and each reflected orientation, one has for every $x$

$$
\frac1{(N)_j}\sum_y\bigl((N)_jH(x,y)\bigr)^{1+\delta}\le e^{CL(N,j)},\qquad
\operatorname{Tr}(H^{p_0})\le e^{CL(N,j)}.
$$

## Depends on

- [Marked-list transition and reflected butterfly kernels](thorp-marked-list-reflected-kernels.md)

## Proof depends on

The proof combines level and representation-dimension contraction with a harmonic estimate over marked lists. The exponent for the row moment is not the exponent of the matrix power in the trace bound.

## Sources

- [Pinned statement and conventions](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ThorpRouting.lean#L1488-L1533).
- [Named Lean proof for this block](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/ThorpRouting/Harmonic/Main.lean).
- [Comparator configuration and permitted axioms](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ThorpRouting.json).
- [Scope of the earlier nine-block formalization](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/238.md#scope).
- The only source given for this statement is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read; we have not checked the statement against a source.

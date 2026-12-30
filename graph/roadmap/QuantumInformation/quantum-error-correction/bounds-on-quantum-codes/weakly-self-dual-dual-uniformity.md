# Uniform incidence in the duals of weakly self-dual codes

Let $n\ge 4$ be even and let $1\le k\le n/2$ be an integer. Write $1_n$ for the
all-ones word and take duals with respect to the binary dot product. Let
$\varphi_{n,k}$ consist of all $k$-dimensional subspaces $C$ of $\mathbb F_2^n$
with $1_n\in C\subseteq C^\perp$.

There is a number $W_{n,k}$ such that for every word $v\in\mathbb F_2^n$ with
an even number of nonzero coordinates, other than $0$ and $1_n$,

$$
\bigl|\{C\in\varphi_{n,k}:v\in C^\perp\}\bigr|=W_{n,k}.
$$

## Depends on

- [Weakly self-dual binary code](weakly-self-dual-binary-code.md)
- [Dual code](../../../InformationTheory/error-correcting-codes/linear-codes/dual.md)

## Proof depends on

- [Dual incidence from two extension counts](weakly-self-dual-dual-incidence-count.md): count extensions of the plane spanned by $1_n$ and $v$, with empty families counted as zero.
- [Uniform extension counts for weakly self-dual codes](weakly-self-dual-extension-uniformity.md): use $s=2$ for each of $k$ and $k+1$ in the range from $2$ to $n/2$.
- [Dimension of the dual code](../../../InformationTheory/error-correcting-codes/linear-codes/finrank-add-finrank-dual.md): the upper dimension limit for a subspace contained in its dual.

## Related topics

- [The greedy Gilbert–Varshamov lemma for code families](greedy-gilbert-varshamov-lemma-for-code-families.md): the full-space version requires uniformity on every nonzero word.

## Sources

- A. R. Calderbank and P. W. Shor, [*Good quantum error-correcting codes exist*](https://arxiv.org/abs/quant-ph/9512032v2), Phys. Rev. A 54 (1996), arXiv:quant-ph/9512032v2, §V, pp. 14–15, (27)–(28) and the two cases preceding (29). The statement here makes explicit the restriction in their count: $1_n$ and $v$ must span a two-dimensional space.

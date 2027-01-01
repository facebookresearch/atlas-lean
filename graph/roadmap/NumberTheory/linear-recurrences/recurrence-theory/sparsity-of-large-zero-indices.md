# Sparsity of large zero indices

**Theorem (Luca, Ouaknine and Worrell, Theorem 5.1, restricted form).** Consider nonzero integer linear recurrence sequences $u=(u_n)_{n\ge 0}$ with a least-order recurrence $u_{n+k}=a_1u_{n+k-1}+\cdots+a_ku_n$ for $n\ge 0$, where $k\ge 1$ and the $a_i$ are integers. Require $a_k\ne 0$, so the characteristic polynomial $x^k-a_1x^{k-1}-\cdots-a_k$ has no zero root. Also require non-degeneracy: the quotient of any two distinct complex roots of this polynomial is not a root of unity.

Let $L$ be the set of positive integers that occur as a [large zero](large-zero-of-an-integer-linear-recurrence.md) of at least one such sequence, using its least-order recurrence to compute the height. For every real $B>0$,

$$
\#(L\cap[1,X])=O\!\left(\frac{X}{(\log X)^B}\right)\qquad\text{as }X\to\infty.
$$

In particular, $L$ has natural density zero among the positive integers. This is a bound on the number of possible indices, not a claim that $L$ is empty.

## Depends on

- [Large zero of an integer linear recurrence](large-zero-of-an-integer-linear-recurrence.md)

## Sources

- F. Luca, J. Ouaknine and J. Worrell, *Conjectural decidability of the Skolem problem*, arXiv:2607.15510v1, §1, Eq. (1), definition of non-degeneracy and discussion of nonzero sequences, p. 2; §3.1, characteristic polynomial following Eq. (3), p. 7; §5, Theorem 5.1, pp. 15–16. <https://arxiv.org/abs/2607.15510v1>

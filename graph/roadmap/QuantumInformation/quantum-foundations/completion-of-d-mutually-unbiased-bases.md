# Completion of d mutually unbiased bases in dimension d

Let $d\ge2$ be an integer. Two orthonormal bases $B$ and $B'$ of $\mathbb C^d$ are *mutually unbiased* if $|\langle u,v\rangle|^2=1/d$ for all $u\in B$ and $v\in B'$. Let $B_1,\dots,B_k$ be orthonormal bases of $\mathbb C^d$, any two of which are mutually unbiased.

1. Then $k\le d+1$.
2. If $k=d$, there is an orthonormal basis $B_{d+1}$ of $\mathbb C^d$ that is mutually unbiased to each of $B_1,\dots,B_d$. It is unique up to the order of its vectors and multiplication of each vector by a complex number of modulus one.

So the largest number of pairwise mutually unbiased bases of $\mathbb C^d$ is never equal to $d$. For $d=6$ this means that six pairwise mutually unbiased bases exist if and only if seven exist. The statement does not say that either family exists.

## Depends on

- [Every finite-dimensional real or complex inner product space has an orthonormal basis](../../Analysis/hilbert-spaces/orthonormal-basis-existence-finite-dimensional.md)

## Proof depends on

- [Simultaneous diagonalization theorem](../not-yet-classified/part-01/commute-iff-exists-orthonormal-basis-for.md), for a common orthonormal eigenbasis of commuting Hermitian matrices

## Expansion

First compare item 1 with W. K. Wootters and B. D. Fields, *Optimal state-determination by mutually unbiased measurements* (Annals of Physics 191, 1989) (not read; unverified), and item 2 with M. Weiner, *A gap for the maximum number of mutually unbiased bases* (Proceedings of the American Mathematical Society 141, 2013) (not read; unverified). A good expansion separates three steps: the traceless diagonal matrices of the bases are pairwise orthogonal for the trace form; for an orthonormal family $a_1,\dots,a_d$ of Hermitian matrices that spans the remaining $d$-dimensional space, $Y\mapsto\sum_ja_jYa_j$ is the orthogonal projection onto this space; and matrices fixed by this map commute with every $a_j$.

## Sources

- The statements are known; the proofs given with this page are derived here.

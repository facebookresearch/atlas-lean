# Norm-one Markov averaging has nonnegative approximate fixed vectors

**Lemma (Bekka, de la Harpe, and Valette, proof of Theorem G.4.4).** Let $G$ be a finitely generated group with a nonempty finite symmetric generating set $S=S^{-1}$. Write $\ell^2(G)$ for the Hilbert space of square-summable complex functions on $G$, with inner product $\langle\cdot,\cdot\rangle$ and norm $\|f\|_2=(\sum_{x\in G}|f(x)|^2)^{1/2}$. For a bounded operator $A$ on this space, write $\|A\|=\sup_{\|f\|_2=1}\|Af\|_2$. Define $M_S$ by

$$
(M_Sf)(x)=\frac{1}{|S|}\sum_{s\in S}f(s^{-1}x) \qquad (x\in G).
$$

If $\|M_S\|=1$, then there is a sequence $(f_n)_{n\ge 1}$ of pointwise nonnegative unit vectors in $\ell^2(G)$ such that

$$
\lim_{n\to\infty}\|M_Sf_n-f_n\|_2=0.
$$

**Proof.** Since $M_S$ is self-adjoint with norm $1$, its spectrum contains some $c\in\{-1,1\}$. Let $B=M_S-cI$, where $I$ is the identity. If $B$ has a nonzero kernel, take every $u_n$ to be the same unit vector in the kernel. Otherwise $B$ has dense range, since $B$ is self-adjoint and the orthogonal complement of its range is its kernel. If $B$ were bounded below, its range would also be closed, and $B$ would have a bounded inverse, contrary to $c$ being a spectral value of $M_S$. Thus in this case we can choose unit vectors $u_n$ with $\|Bu_n\|_2<1/n$. In either case $\|M_Su_n-cu_n\|_2\to0$.

Set $f_n=|u_n|$ pointwise. These are nonnegative unit vectors. The averaging formula gives $|M_Su_n|\le M_Sf_n$ pointwise, so the triangle inequality and contractivity give

$$
|\langle M_Su_n,u_n\rangle|\le \langle M_Sf_n,f_n\rangle\le 1.
$$

The left side tends to $|c|=1$. Since $\|M_Sf_n\|_2\le 1$, expanding the squared norm gives $\|M_Sf_n-f_n\|_2^2\le 2(1-\langle M_Sf_n,f_n\rangle)\to0$.

## Proof depends on

- [Symmetric random walk averaging is a self-adjoint contraction](symmetric-random-walk-self-adjoint-contraction.md)

## Sources

- Bachir Bekka, Pierre de la Harpe, and Alain Valette, *Kazhdan's Property (T)*, Cambridge University Press (2008), Appendix G, Lemma G.4.1, p. 461, proof of Theorem G.4.4, (iii) implies (ii), p. 465, and Remark G.4.7, p. 466, [DOI 10.1017/CBO9780511542749](https://doi.org/10.1017/CBO9780511542749).

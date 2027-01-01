# Symmetric random walk averaging is a self-adjoint contraction

**Lemma (Bekka, de la Harpe, and Valette, § G.4 and Remark G.4.7).** Let $G$ be a finitely generated group with a nonempty finite symmetric generating set $S=S^{-1}$. On the Hilbert space $\ell^2(G)$ of square-summable complex functions on $G$, define

$$
(M_Sf)(x)=\frac{1}{|S|}\sum_{s\in S}f(s^{-1}x) \qquad (x\in G).
$$

Then $M_S$ is self-adjoint and its operator norm satisfies $\|M_S\|\le 1$.

**Proof.** Write $L_s f(x)=f(s^{-1}x)$. Left translation is unitary with adjoint $L_{s^{-1}}$, so the adjoint of the average is the same average, since inversion permutes $S$. The triangle inequality bounds the norm of the average by the average of the norms of the translations, which is $1$.

## Depends on

- [Left translation of a function on a group](left-translate.md)

## Sources

- Bachir Bekka, Pierre de la Harpe, and Alain Valette, *Kazhdan's Property (T)*, Cambridge University Press (2008), Appendix G, § G.4 opening paragraphs, p. 461, and Remark G.4.7, p. 466, [DOI 10.1017/CBO9780511542749](https://doi.org/10.1017/CBO9780511542749).

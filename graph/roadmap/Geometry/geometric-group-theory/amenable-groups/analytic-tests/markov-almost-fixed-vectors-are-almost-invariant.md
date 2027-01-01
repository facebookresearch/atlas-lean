# Almost fixed vectors for Markov averaging are almost invariant under translations

**Lemma (Bekka, de la Harpe, and Valette, proof of Proposition G.4.2).** Let $G$ be a group with a nonempty finite symmetric generating set $S$. Write $\ell^2(G)$ for the Hilbert space of square-summable complex functions on $G$, with inner product $\langle f,h\rangle=\sum_{x\in G}f(x)\overline{h(x)}$ and norm $\|f\|_2=\langle f,f\rangle^{1/2}$. For $g\in G$, write $L_g f(x)=f(g^{-1}x)$ for left translation, and set $M_S=|S|^{-1}\sum_{s\in S}L_s$. If $(f_n)_{n\ge 1}$ is a sequence of unit vectors in $\ell^2(G)$ with $\|M_Sf_n-f_n\|_2\to0$, then $\|L_g f_n-f_n\|_2\to0$ for every $g\in G$, uniformly over each finite subset of $G$.

**Proof.** Unitarity of the translations gives

$$
\frac{1}{|S|}\sum_{s\in S}\|L_s f_n-f_n\|_2^2=2\bigl(1-\operatorname{Re}\langle M_Sf_n,f_n\rangle\bigr).
$$

The right side tends to zero by the approximate fixed-vector hypothesis. Every summand is nonnegative, so the translation error tends to zero for each $s\in S$. The elements for which the translation error tends to zero form a subgroup, by unitarity and the triangle inequality. Since this subgroup contains $S$, it is all of $G$. On a finite subset the maximum of finitely many such errors also tends to zero.

## Depends on

- [Left translation of a function on a group](left-translate.md)

## Sources

- Bachir Bekka, Pierre de la Harpe, and Alain Valette, *Kazhdan's Property (T)*, Cambridge University Press (2008), Appendix G, proof of Proposition G.4.2, (ii) implies (i), pp. 462–463, specialized to the uniform measure on the finite set $S$, [DOI 10.1017/CBO9780511542749](https://doi.org/10.1017/CBO9780511542749).

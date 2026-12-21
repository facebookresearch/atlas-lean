# Smith summands of large smash powers of partially type n spectra are strongly type n

Fix a prime $p$, an integer $n>0$, and a [partially type $n$](partially-type-n.md) spectrum $X$. Write $X^{(r)}$ for its $r$-fold [smash product](../../stable-homotopy-theory/smash-product-of-spectra.md). For a positive integer $\ell$, set $V=H^*(X^{(\ell)};\mathbb F_p)$, with its action by the [mod-$p$ Steenrod algebra](../../stable-homotopy-theory/steenrod-algebra-and-adams-spectral-sequence/steenrod-algebra.md). Let $k_V$ be the positive integer and $e_V\in\mathbb Z_{(p)}[\Sigma_{k_V}]$ the idempotent that Smith's construction attaches to the graded vector space $V$, as written out in the Expansion below. The [symmetric group](../../../../GroupTheory/automorphisms/automorphism-groups/symmetric-group.md) $\Sigma_{k_V}$ acts on $X^{(\ell k_V)}=(X^{(\ell)})^{(k_V)}$ by permuting the $k_V$ factors, hence so does $\mathbb Z_{(p)}[\Sigma_{k_V}]$, and $e_V(X^{(\ell k_V)})$ denotes the direct limit of $X^{(\ell k_V)}\xrightarrow{e_V}X^{(\ell k_V)}\xrightarrow{e_V}\cdots$, the summand that $e_V$ splits off. For all sufficiently large $\ell$, the spectrum

$$
Y=e_V(X^{(\ell k_V)})
$$

is [strongly type $n$](strongly-type-n.md).

## Depends on

- [Partially type n](partially-type-n.md)
- [Strongly type n](strongly-type-n.md)
- [The mod-p Steenrod algebra](../../stable-homotopy-theory/steenrod-algebra-and-adams-spectral-sequence/steenrod-algebra.md)
- [Symmetric group: the group of permutations of a set](../../../../GroupTheory/automorphisms/automorphism-groups/symmetric-group.md)
- [The smash product of spectra](../../stable-homotopy-theory/smash-product-of-spectra.md)

## Proof depends on

- [Partially type n](partially-type-n.md)
- [Strongly type n](strongly-type-n.md)
- [Free module](../../../../LinearAlgebra/bases-and-dimension/free-module.md)
- [Sign of a permutation of a finite set](../../../../GroupTheory/permutation-groups/symmetric-groups/sign-of-a-permutation/sign-of-a-permutation.md)
- [Partitions, Young diagrams and Young tableaux](../../../../RepresentationTheory/finite-group-representations/representations-of-symmetric-groups/young-diagrams-and-tableaux.md)
- [Row and column subgroups of a Young tableau](../../../../RepresentationTheory/finite-group-representations/representations-of-symmetric-groups/row-and-column-subgroups.md)
- [Young projectors](../../../../RepresentationTheory/finite-group-representations/representations-of-symmetric-groups/young-projectors.md)
- [Specht module $V_\lambda$](../../../../RepresentationTheory/finite-group-representations/representations-of-symmetric-groups/specht-module.md)
- [The product of the Young projectors is proportional to an idempotent](../../../../RepresentationTheory/finite-group-representations/representations-of-symmetric-groups/young-symmetrizer-quasi-idempotent.md)
- [Dimension of $V_\lambda$ from the Frobenius character formula](../../../../RepresentationTheory/finite-group-representations/representations-of-symmetric-groups/dimension-formula.md)

## Expansion

- Define, writing $V=V^+\oplus V^-$ for the parts of $V$ in even and odd degrees, $m_V=\dim V^++\lfloor\dim V^-/(p-1)\rfloor$ and $k_V=(p-1)\binom{m_V+1}{2}$; at $p=2$ the signs are trivial, $m_V=\dim V$, and the idempotent $e_V$ below is the $e_m$ of Section C.1 with $m=\dim V$ (Ravenel, 2026, Appendix C, Sections C.1 (for $p=2$) and C.2).
- Define the action of $\Sigma_{k_V}$ on $V^{\otimes k_V}$ by $\sigma(v_1\otimes\cdots\otimes v_{k_V})=\pm\,v_{\sigma^{-1}(1)}\otimes\cdots\otimes v_{\sigma^{-1}(k_V)}$, permuting the tensor factors with a sign $-1$ each time two factors from $V^-$ are interchanged (Ravenel, 2026, Appendix C, Section C.2).
- Define $e_V\in\mathbb Q[\Sigma_{k_V}]$ as follows: with $m=m_V$, take the [Young diagram](../../../../RepresentationTheory/finite-group-representations/representations-of-symmetric-groups/young-diagrams-and-tableaux.md) $\lambda$ of the partition $k_V=k_1+\dots+k_m$ with $k_i=(p-1)(m+1-i)$, labelled $1,\dots,k_V$ along its rows, its [row-preserving subgroup $\Sigma_R$ and column-preserving subgroup $\Sigma_C$](../../../../RepresentationTheory/finite-group-representations/representations-of-symmetric-groups/row-and-column-subgroups.md), set $\tilde e=\sum_{r\in\Sigma_R,\,c\in\Sigma_C}(-1)^c\,rc\in\mathbb Z[\Sigma_{k_V}]$, where $(-1)^c$ is the [sign](../../../../GroupTheory/permutation-groups/symmetric-groups/sign-of-a-permutation/sign-of-a-permutation.md) of $c$, so that $\tilde e=|\Sigma_R|\,|\Sigma_C|\,c_\lambda$ for the product $c_\lambda$ of the [Young projectors](../../../../RepresentationTheory/finite-group-representations/representations-of-symmetric-groups/young-projectors.md) of $\lambda$, and $e_V=\tilde e/\mu$, where $\mu$ is the integer with $\tilde e^2=\mu\tilde e$ (Ravenel, 2026, Appendix C, Sections C.1–C.2).
- Prove that $c_\lambda^2=\frac{k_V!}{|\Sigma_R|\,|\Sigma_C|\,\dim V_\lambda}\,c_\lambda$, where $V_\lambda$ is the [Specht module](../../../../RepresentationTheory/finite-group-representations/representations-of-symmetric-groups/specht-module.md) of $\lambda$ ([The product of the Young projectors is proportional to an idempotent](../../../../RepresentationTheory/finite-group-representations/representations-of-symmetric-groups/young-symmetrizer-quasi-idempotent.md)).
- Prove that $\dim V_\lambda=\frac{k_V!}{\ell_1!\cdots\ell_m!}\prod_{1\le i<j\le m}(\ell_i-\ell_j)$ with $\ell_i=k_i+m-i$ ([Dimension of $V_\lambda$ from the Frobenius character formula](../../../../RepresentationTheory/finite-group-representations/representations-of-symmetric-groups/dimension-formula.md)).
- Prove that $\mu$ is prime to $p$ (Ravenel, 2026, Lemma C.1.4).
- Prove that if a finite-dimensional graded $V=U\oplus F$ is a module over $E(Q_i)$, or at odd $p$ over $T_t$, with $F$ a nontrivial [free module](../../../../LinearAlgebra/bases-and-dimension/free-module.md), then $e_V V^{\otimes k_V}$ is free (Ravenel, 2026, Theorem C.2.2).
- Prove that at odd $p$ each exterior algebra $E(Q_i)$ is a sub-Hopf algebra of the Steenrod algebra (Ravenel, 2026, Lemma C.3.1).
- Prove that at odd $p$, for each $t>0$, the subalgebra $T_t$ generated by the $P_t^s$ with $s<t$ is a sub-Hopf algebra of the Steenrod algebra, isomorphic to the dual of $P(x)/(x^{p^t})$ with $|x|$ even (Ravenel, 2026, Lemma C.3.1).
- Prove that at $p=2$ each exterior algebra $E(Q_i)$ is a sub-Hopf algebra of the Steenrod algebra (stated without proof in Ravenel, 2026, Lemma C.3.1).
- Prove that at $p=2$, for each $t>0$, the subalgebra $T_t$ generated by the $P_t^s$ with $s<t$ is a sub-Hopf algebra of the Steenrod algebra, isomorphic to the dual of $P(x)/(x^{2^t})$ (stated without proof in Ravenel, 2026, Lemma C.3.1).
- Prove that if $Q_i$ acts nontrivially on $H^*(X;\mathbb F_p)$, then for every $\ell>0$ the tensor power $H^*(X;\mathbb F_p)^{\otimes\ell}$ contains a summand free over $E(Q_i)$ (stated without proof in Ravenel, 2026, proof of Theorem C.3.2).
- Prove that if $x\in H^*(X;\mathbb F_p)$ has $P_t^0x\ne0$, then for $\ell\ge p^t-1$ the $T_t$-submodule of $H^*(X;\mathbb F_p)^{\otimes\ell}$ generated by $x^{\otimes\ell}$ is free (stated without proof in Ravenel, 2026, proof of Theorem C.3.2).
- Prove that if $H^*(Y;\mathbb F_p)$ is free over each $E(Q_i)$ and each $T_t$ named in Definition 6.2.3(a), then the Margolis homology groups in condition 1 of [strongly type $n$](strongly-type-n.md) vanish (stated without proof in Ravenel, 2026, proof of Theorem C.3.2).
- Prove that $Y$ satisfies conditions 2 and 3 of [strongly type $n$](strongly-type-n.md) (stated without proof in Ravenel, 2026, Theorem C.3.2, whose proof argues condition 1 only).

## Sources

- D. C. Ravenel, [*Nilpotence and Periodicity in Stable Homotopy Theory*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/nilpb2026.pdf), Annals of Mathematics Studies 128, Princeton University Press, 1992, Theorem C.3.2 and its proof (which argues condition (a) only); Lemma C.3.1; Section 6.4; read in the author's posted copy of the book, revised October 2026 (PDF created 2026-11-17, SHA-256 0879fb4f1521db1780df1b1a52667ca942cdc76468b2ba5697c773f92ed639d5), whose numbering the locators follow.

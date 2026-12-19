# Reduced singular instanton homology of the unlink

**Lemma (Kronheimer–Mrowka, Proposition 8.11 and §8.7).** Let $n\geq 1$ and let $U_n\subset S^3$ be an oriented unlink with enumerated components $K_1,\ldots,K_n$. Put the marked point $x\in K_n$ and choose a nonzero normal vector $v$ to $K_n$ at $x$. Write $V=\mathbb Z v_-\oplus\mathbb Z v_+$ for the free abelian group on $v_-$ and $v_+$, and let $Q=V/\langle v_-\rangle$, with $\bar v_+$ the class of $v_+$. All tensor products are over $\mathbb Z$ and $V^{\otimes 0}=\mathbb Z$.

The unreduced group $I^\sharp(U_n)$ is formed by adding a disjoint Hopf link at infinity with a marking arc joining its two components, and taking singular instanton Floer homology of the resulting link. Fix a generator of $I^\sharp(\emptyset)\cong\mathbb Z$. With this choice, the canonical identification $I^\sharp(U_n)\cong V^{\otimes n}$ assigns the $i$th factor to $K_i$. The map $I^\sharp(U_n)\to I^\natural(U_n)$ in the skein exact sequence is the canonical quotient surjection: under the identifications

$$
I^\sharp(U_n)\cong V^{\otimes n},\qquad I^\natural(U_n)\cong V^{\otimes(n-1)}\otimes Q,
$$

it applies the quotient map $V\to Q$ to the marked factor and the identity to each unmarked factor.

For an oriented pair-of-pants cobordism supported in a ball disjoint from the unaffected circles, the unreduced merge $\nabla:V\otimes V\to V$ and split $\Delta:V\to V\otimes V$ are determined by the following values on the bases (Lemma 8.7):

$$
\begin{aligned}
\nabla(v_+\otimes v_+)&=v_+, & \nabla(v_+\otimes v_-)&=v_-,\\
\nabla(v_-\otimes v_+)&=v_-, & \nabla(v_-\otimes v_-)&=0,\\
\Delta(v_+)&=v_-\otimes v_+ + v_+\otimes v_-, & \Delta(v_-)&=v_-\otimes v_-.
\end{aligned}
$$

For the reduced groups, consider only standard local oriented saddles. Such a cobordism is a single oriented saddle that is a product on the unaffected circles and near the marked point; the marked point keeps its position, and the normal vector is transported along this constant track. The marked links at the two ends do not determine the decorated cobordism: a cobordism that interchanges two unaffected circles has the same ends as the product and need not act by the identity.

A standard saddle merging two unmarked circles acts by $\nabla$ on their factors, and a standard saddle splitting one unmarked circle into two acts by $\Delta$ on its factor. In both cases the map is the identity on all unaffected factors, including $Q$.

A standard saddle merging a marked and an unmarked circle, or splitting a marked circle into one marked and one unmarked circle, acts on the affected factors by the quotient of the unreduced merge or split map. With the marked factor last and the oriented cobordism sign conventions, these reduced maps are

$$
\begin{aligned}
\nabla_r:V\otimes Q&\longrightarrow Q, & v_+\otimes\bar v_+&\longmapsto\bar v_+, & v_-\otimes\bar v_+&\longmapsto 0,\\
\Delta_r:Q&\longrightarrow V\otimes Q, & \bar v_+&\longmapsto v_-\otimes\bar v_+.
\end{aligned}
$$

Both maps act by the identity on the spectator factors. In the unreduced split of $v_+$, the two terms are $v_-\otimes v_+$ and $v_+\otimes v_-$; only the first survives the marked-factor quotient. In the merge, multiplying by the unmarked $v_+$ preserves the marked class, while multiplying by $v_-$ gives a class killed by the quotient.

## Depends on

- [Reduced singular instanton homology of a marked link](reduced-singular-instanton-homology.md)

## Sources

- P. B. Kronheimer and T. S. Mrowka, *Khovanov homology is an unknot-detector*, Publ. Math. Inst. Hautes Études Sci. 113 (2011), 97–208, [doi:10.1007/s10240-010-0030-y](https://doi.org/10.1007/s10240-010-0030-y); [arXiv:1005.4346v1](https://arxiv.org/pdf/1005.4346v1), §8.1, p. 110 (unreduced input); §8.2, p. 113 (generator convention and Figure 13); Lemma 8.7, p. 116 (unreduced saddle maps); Proposition 8.11, p. 120 (canonical tensor identification and local saddles); §8.7, pp. 121–122 (skein quotient and saddle maps with and without the marked circle).

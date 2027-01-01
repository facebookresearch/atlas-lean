# The first-order Calabi–Yau map agrees with the quilt functor

**Lemma (Ganatra, Proposition 12.2).** Let $\mathcal W$ be the wrapped Fukaya category of a $2n$-dimensional Liouville manifold $M$ over a field $\mathbb K$ in Ganatra's setup. Let $\mathcal M$ be Ganatra's quilt functor from the auxiliary wrapped category $\mathcal W^2$ on $M^-\times M$ to $\mathcal W$-bimodules, where $M^-$ has the opposite symplectic form and $\Delta$ is the geometric diagonal. For objects $A,B$ of $\mathcal W$, use the identifications $\mathcal M(\Delta)=\mathcal W_\Delta$ and $\mathcal M(A\times B)=\mathcal Y_A^l\otimes_{\mathbb K}\mathcal Y_B^r$, with $\mathcal Y_A^l$ and $\mathcal Y_B^r$ the left and right Yoneda modules. Thus the first-order functor map $\mathcal M^1_{\Delta,A\times B}$ has source $\operatorname{hom}_{\mathcal W^2}(\Delta,A\times B)=\operatorname{hom}_{\mathcal W}(A,B)[-n]$ and target

$$
\mathcal W^!(A,B)=\operatorname{hom}_{\mathcal W-\mathcal W}(\mathcal W_\Delta,\mathcal Y_A^l\otimes_{\mathbb K}\mathcal Y_B^r),
$$

the indicated bimodule Hom complex. Shifting source and target by $n$ gives exactly the two-output component with no exterior inputs to $\mathcal{CY}$:

$$
\mathcal{CY}^{0|1|0}_{A,B}\colon \mathcal W_\Delta(A,B)=\operatorname{hom}_{\mathcal W}(A,B)\longrightarrow\mathcal W^!(A,B)[n].
$$

Unfolding the quilted strip labeled by $\Delta$ and $A\times B$ gives the two-output disk with its two distinguished inputs at fixed cross-ratio. The additional marked points are precisely those used to evaluate the resulting bimodule premorphism. The unfolded Floer problem is the one defining the corresponding disk count, so the maps agree in every component of that premorphism.

## Depends on

- [Ganatra's two-output disk map is a closed bimodule morphism](ganatra-two-output-disk-bimodule-morphism.md)

## Sources

- S. Ganatra, *Symplectic cohomology and duality for the wrapped Fukaya category*, Ph.D. thesis, MIT, 2012; [arXiv:1304.7312](https://arxiv.org/pdf/1304.7312), §11, proof of Corollary 11.1 and proof of Theorem 1.2, p. 126; §12, Proposition 12.2, equations (12.24)–(12.26) and Figure 23, p. 130.

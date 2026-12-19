# Ganatra's two-output disk map is a closed bimodule morphism

**Lemma (Ganatra, Proposition 12.1).** Let $\mathcal W$ be Ganatra's wrapped Fukaya category of a $2n$-dimensional Liouville manifold over a field $\mathbb K$. For objects $A,B$ of $\mathcal W$, the diagonal bimodule has $\mathcal W_\Delta(A,B)=\operatorname{hom}_{\mathcal W}(A,B)$. Write $\mathcal Y_A^l$ and $\mathcal Y_B^r$ for the left and right Yoneda modules of $A$ and $B$. In the inverse dualizing bimodule $\mathcal W^!$, the complex at $(A,B)$ is

$$
\mathcal W^!(A,B)=\operatorname{hom}_{\mathcal W-\mathcal W}(\mathcal W_\Delta,\mathcal Y_A^l\otimes_{\mathbb K}\mathcal Y_B^r),
$$

where $\operatorname{hom}_{\mathcal W-\mathcal W}$ is the complex of $A_\infty$ bimodule premorphisms.

Define $\mathcal{CY}^{l|1|k}$ by giving each $t|1|s$ component of its value, for nonnegative integers $k,l,s,t$. Use a disk with two negative boundary punctures (the outputs) at $1$ and $-1$ and two distinguished positive boundary punctures (the inputs $a$ and $b$) at $i$ and $-i$ in the unit disk. These positions fix the cross-ratio. In counterclockwise order the four intervening boundary intervals carry $k,l,s,t$ additional inputs, labeled $a_1,\ldots,a_k$, $b_1,\ldots,b_l$, $c_1,\ldots,c_s$, and $d_1,\ldots,d_t$, respectively. Label the boundary segments by Lagrangian branes and take the inputs in the wrapped morphism complexes specified by adjacent labels. Set

$$
\bigl(\mathcal{CY}^{l|1|k}(b_l,\ldots,b_1,a,a_k,\ldots,a_1)\bigr)^{t|1|s}(d_t,\ldots,d_1,b,c_s,\ldots,c_1)
$$

to the signed count of rigid Floer solutions on these disks, valued in the tensor product of the wrapped morphism complexes at the two outputs. Thus $a$ is the diagonal input for $\mathcal{CY}$ and $b$ is the diagonal input for the bimodule premorphism it returns. These operations assemble to a closed degree-zero morphism $\mathcal{CY}\colon\mathcal W_\Delta\to\mathcal W^![n]$, where $[n]$ is cohomological shift. In particular, $\mathcal{CY}^{0|1|0}_{A,B}$ is the component on $\mathcal W_\Delta(A,B)$ with no exterior inputs to $\mathcal{CY}$; its value can still have $t|1|s$ components.

Let $\delta$ be the differential on the complex of bimodule premorphisms from $\mathcal W_\Delta$ to $\mathcal W^![n]$. In the compactified one-dimensional moduli spaces, disks that bubble off among the first string of inputs give source structure terms. Bubbles among the second string give terms in the internal differential of the target Hom complex. Degenerations where an output of the two-output disk feeds a one-output disk give the higher target bimodule action terms. Together with strip breaking, the signed boundary count says that applying the source structure maps before $\mathcal{CY}$ agrees with applying the target structure maps after it. This is $\delta\mathcal{CY}=0$.

## Depends on

- [Smooth Calabi–Yau structures and Van den Bergh duality](../hochschild-calculus-and-calabi-yau-structures/smooth-calabi-yau-structures-and-van-den-bergh-duality.md)

## Sources

- S. Ganatra, *Symplectic cohomology and duality for the wrapped Fukaya category*, Ph.D. thesis, MIT, 2012; [arXiv:1304.7312](https://arxiv.org/pdf/1304.7312), §12, Definitions 12.1–12.3, equations (12.16) and (12.22), and Proposition 12.1, pp. 127–130.

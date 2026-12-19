# C-representations are determined up to isomorphism by their Sen operators

Let $K$ be a $p$-adic field in the sense of Fontaine–Ouyang, a complete discretely valued field of characteristic $0$ whose residue field is perfect of characteristic $p$, $C$ the completion of $\bar K$, $G = G_K$, and $K_\infty/K$ a fixed totally ramified $\mathbb{Z}_p$-extension, as on [Sen's operator of a C-representation](sen-operator.md). Let $W^1$ and $W^2$ be $C$-representations of $G$, and $\Theta^1$ and $\Theta^2$ their Sen operators. Then $W^1$ and $W^2$ are isomorphic, that is, there is an isomorphism $F \colon W^1 \to W^2$ of $C$-vector spaces with $\sigma \circ F = F \circ \sigma$ for all $\sigma \in G$, if and only if $\Theta^1$ and $\Theta^2$ are similar, that is, there is an isomorphism $f \colon W^1 \to W^2$ of $C$-vector spaces with $\Theta^2 \circ f = f \circ \Theta^1$.

## Depends on

- [Sen's operator of a C-representation](sen-operator.md), for the Sen operators $\Theta^1$ and $\Theta^2$

## Proof depends on

- [Sen's operator of direct sums, tensor products, Hom and subrepresentations](sen-operator-of-sums-tensor-products-and-homs.md), for (3): for $W = \operatorname{Hom}_C(W^1, W^2)$ with its usual action of $G$ and Sen operator $\Theta_W$, a $C$-linear map $f \colon W^1 \to W^2$ lies in $\operatorname{Ker}\Theta_W$ if and only if $\Theta^2 \circ f = f \circ \Theta^1$
- [Kernel of Sen's operator and C-admissibility](kernel-of-the-sen-operator.md), for $\operatorname{Ker}\Theta_W = C \otimes_K W^G$: an isomorphism $F \in W^G$ is a similarity, and a similarity $f \in C \otimes_K W^G$, written in a $K$-basis $f_1, \dots, f_m$ of $W^G$, makes $\det(t_1 \bar f_1 + \dots + t_m \bar f_m)$, with $\bar f_i$ the matrix of $f_i$ in fixed bases of $W^1$ and $W^2$, a nonzero polynomial in $t_1, \dots, t_m$
- a nonzero polynomial over the infinite field $K$ takes a nonzero value at some point of $K^m$, which gives $\lambda_1, \dots, \lambda_m \in K$ with $F = \lambda_1 f_1 + \dots + \lambda_m f_m$ an isomorphism in $W^G$
- [Determinant specialization for equivariant C-linear isomorphisms](determinant-specialization-for-equivariant-isomorphisms.md), to pass from an invertible map in the $C$-span of the $G$-equivariant maps to a $G$-equivariant isomorphism

## Expansion


The [determinant specialization lemma](determinant-specialization-for-equivariant-isomorphisms.md) isolates the last step of Fontaine–Ouyang, §4.3.4, Theorem 4.42, pp. 104–105: after the Hom formula and the kernel theorem put a similarity in the $C$-span of the $G$-equivariant maps, the lemma produces a $G$-equivariant isomorphism. The locator for the classification in Sen, *Invent. Math.* 62 (1980), 89–116, remains to be verified.

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26),
  archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  §4.3.4, Theorem 4.42 with its proof, pp. 104–105 (isomorphism of $W^1$ and $W^2$, and similarity of $\Theta^1$ and $\Theta^2$, defined in the proof, p. 104, which uses Corollary 4.36 (3) and Theorem 4.40).

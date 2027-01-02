# Determinant specialization for equivariant C-linear isomorphisms

**Lemma (Fontaine–Ouyang, §4.3.4, proof of Theorem 4.42, pp. 104–105).** Let $K$ be a complete discretely valued field of characteristic $0$ with perfect residue field of characteristic $p$, let $\bar K$ be an algebraic closure of $K$, let $C$ be its completion, and let $G=\operatorname{Gal}(\bar K/K)$. Let $W^1$ and $W^2$ be $C$-representations of $G$, that is, finite-dimensional $C$-vector spaces with continuous semilinear $G$-actions. If the $C$-span in $\operatorname{Hom}_C(W^1,W^2)$ of the $G$-equivariant maps contains an isomorphism, then there is a $G$-equivariant $C$-linear isomorphism $W^1\to W^2$.

## Depends on

- [Sen's operator of a C-representation](sen-operator.md), for the setting and the notion of a $C$-representation

## Proof

Write an isomorphism in the given span as $c_1f_1+\cdots+c_mf_m$, where $c_i\in C$ and each $f_i$ is $G$-equivariant. In fixed bases of $W^1$ and $W^2$, let $A_i$ be the matrix of $f_i$. The two spaces have the same dimension, so the determinant polynomial

$$
P(t_1,\ldots,t_m)=\det(t_1A_1+\cdots+t_mA_m)
$$

is defined over $C$. It is nonzero because $P(c_1,\ldots,c_m)\ne 0$. Since $K$ is infinite, $P$ cannot vanish at every point of $K^m$. Choose $\lambda_1,\ldots,\lambda_m\in K$ at which it is nonzero. Then $\lambda_1 f_1+\cdots+\lambda_m f_m$ is invertible and is $G$-equivariant because $G$ fixes each coefficient $\lambda_i$.

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26), archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>: §4.3.4, proof of Theorem 4.42, pp. 104–105, the sufficiency argument from an isomorphism in the scalar extension of the invariant Hom space to one in the invariant Hom space itself.

# Independent cycle-support pairs form torus grids

Let $X_1,X_2,Y_1,Y_2$ be jointly distributed variables, each uniform on its own nonempty finite set of positive-probability values. Assume the joint law of the two pairs $(X_1,X_2)$ and $(Y_1,Y_2)$ is the product of their pair laws. Write $H$ for Shannon entropy in bits. Assume that for each pair $(A,B)$ among $(X_1,X_2)$ and $(Y_1,Y_2)$, there is a joint law of $(A,B,U)$ that preserves the law of $(A,B)$, gives $U$ two values of probability $1/2$ each, and satisfies

$$
\begin{gathered}
H(A,U)=H(A)+H(U),\qquad H(B,U)=H(B)+H(U),\\
H(A,B,U)=H(A,U)=H(B,U)=H(A,B).
\end{gathered}
$$

Put a simple undirected graph on the positive-probability quadruples $(x_1,x_2,y_1,y_2)$, with two vertices adjacent exactly when they differ in one coordinate. Each connected component is isomorphic to a grid on $(\mathbb Z/(2a)\mathbb Z)\times(\mathbb Z/(2b)\mathbb Z)$ for some integers $a,b\ge 2$, where grid neighbors agree in one coordinate and differ by $1$ or $-1$ in the other, modulo that coordinate's modulus.

## Depends on

- [Shannon entropy](../../entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/shannon-entropy.md)

## Proof depends on

- [An entropy criterion for bipartite supports that are unions of cycles](cycle-support-entropy-criterion.md)

## Sources

- C. T. Li, "The undecidability of conditional affine information inequalities and conditional independence implication with a binary constraint", IEEE Transactions on Information Theory 68 (2022), 7685–7701, doi:10.1109/TIT.2022.3190800; arXiv:2104.05634v4, Section IV-A, the torus predicate and Figure 1, pp. 5–6; Section IV-D, horizontal and vertical edge descriptions, p. 9.

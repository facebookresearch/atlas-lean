# Stallings' free-product splitting for torsion-free groups with infinitely many ends

Every finitely generated torsion-free group with infinitely many ends splits as a nontrivial free product $A * B$ ($A \ne 1$, $B \ne 1$), and every finitely generated torsion-free group with $e(G) > 1$ is either infinite cyclic or a nontrivial free product.

**Theorem (Stallings, 1968).** Let $G$ be a finitely generated torsion-free group.

1. If $e(G) = \infty$, then $G \cong A * B$ for nontrivial groups $A \ne 1$ and $B \ne 1$.
2. More generally, if $e(G) > 1$, then either $G \cong \mathbb{Z}$ (when $e(G) = 2$) or $G$ splits as a nontrivial free product (when $e(G) = \infty$).

**Proof.** By Stallings' theorem on ends of groups, $e(G) > 1$ implies that $G$ splits nontrivially over a finite subgroup $C$ as either an amalgamated free product $A *_C B$ ($[A : C] \ge 2, [B : C] \ge 2$) or an HNN extension $A *_\varphi$ over an isomorphism between finite subgroups $C_1, C_2 \le A$. Since $G$ is torsion-free, the only finite subgroup of $G$ is $\{1\}$. Hence either $G \cong A * B$ with $A, B \ne 1$, or $G \cong A * \mathbb{Z}$. By the $e(G) = 2$ boundary clause of Stallings' theorem (or Hopf–Freudenthal: $e(G) = 2$ iff $G$ is virtually $\mathbb{Z}$, and a torsion-free virtually $\mathbb{Z}$ group is isomorphic to $\mathbb{Z}$), $e(G) = 2$ forces $A = 1$ and $G \cong \mathbb{Z}$ (excluding every nontrivial free product, which has $e(G) = \infty$), while $e(G) = \infty$ forces a nontrivial free product $A * B$ ($A, B \ne 1$).

## Depends on

- [Stallings' theorem on ends of groups](stallings-ends-theorem.md)
- [Free product of monoids and groups](../../../../GroupTheory/free-groups/free-products/free-product.md)

## Proof depends on

- [Stallings' theorem on ends of groups](stallings-ends-theorem.md)
- [Hopf–Freudenthal theorem on the number of ends](hopf-freudenthal-ends-theorem.md)

## Sources

- John R. Stallings, *On torsion-free groups with infinitely many ends*, Annals of Mathematics 88 (1968), 312–334, [DOI 10.2307/1970577](https://doi.org/10.2307/1970577).

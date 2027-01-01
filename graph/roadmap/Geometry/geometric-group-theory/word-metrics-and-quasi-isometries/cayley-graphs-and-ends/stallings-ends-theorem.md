# Stallings' theorem on ends of groups

A finitely generated group $G$ has more than one end ($e(G) > 1$) if and only if $G$ splits nontrivially over a finite subgroup, either as an amalgamated free product $A *_C B$ with $[A : C] \ge 2$ and $[B : C] \ge 2$ or as an HNN extension $A *_\varphi$ over an isomorphism between finite subgroups.

**Theorem (Stallings).** Let $G$ be a finitely generated group. Then $e(G) > 1$ (equivalently $e(G) \in \{2, \infty\}$) if and only if at least one of the following holds:

1. $G \cong A *_C B$ is an amalgamated free product over a finite subgroup $C$ with $[A : C] \ge 2$ and $[B : C] \ge 2$; or
2. $G \cong A *_\varphi$ is an HNN extension over an isomorphism $\varphi : C_1 \xrightarrow{\sim} C_2$ between finite subgroups $C_1, C_2 \le A$.

Moreover, $e(G) = 2$ occurs precisely in the boundary cases where $G \cong A *_C B$ with $C$ finite and $[A : C] = [B : C] = 2$ (so $A$ and $B$ are finite), or $G \cong C *_\varphi \cong C \rtimes_\varphi \mathbb{Z}$ with $C$ finite and $\varphi \in \operatorname{Aut}(C)$ (so $C_1 = C_2 = C$); in all other nontrivial splittings over a finite subgroup, $e(G) = \infty$.

## Expansion

Decompose Dunwoody's geometric proof of Stallings' theorem into:

1. **Almost-invariant sets and cuts**: finite-coboundary subsets $E \subseteq G$ ($E g \mathbin{\triangle} E$ finite for all $g \in G$) and their correspondence with $H^1(G; \mathbb{Z}_2 G)$ and separations of $\operatorname{Cay}(G, S)$ when $e(G) > 1$.
2. **Minimal-coboundary nested cut systems (Dunwoody 1979)**: existence of a $G$-invariant nested family of finite-coboundary proper cuts in a locally finite Cayley graph with $e(G) > 1$.
3. **Tree dual to a nested cut system**: construction of the simplicial tree $T$ dual to a $G$-invariant nested cut system, with finite edge stabilizers and no global fixed point.
4. **Passage to amalgam or HNN splitting**: applying Bass–Serre theory to the action $G \curvearrowright T$ (after barycentric subdivision to eliminate inversions) to obtain a nontrivial splitting over a finite edge stabilizer.

## Depends on

- [Space of ends of a finitely generated group](ends-of-a-finitely-generated-group.md)
- [Quasi-isometry invariance of the space of ends](quasi-isometry-invariance-of-ends.md)
- [Amalgamated free product (pushout of groups)](../../../../GroupTheory/free-groups/free-products/amalgamated-free-product.md)
- [HNN extension of a group](../../../../GroupTheory/free-groups/free-products/hnn-extension.md)
- [Index of a subgroup](../../../../GroupTheory/group-basics/cosets-index-and-normality/subgroup-index.md)

## Proof depends on

- [Hopf–Freudenthal theorem on the number of ends](hopf-freudenthal-ends-theorem.md)
- [Amalgamated free product (pushout of groups)](../../../../GroupTheory/free-groups/free-products/amalgamated-free-product.md)
- [HNN extension of a group](../../../../GroupTheory/free-groups/free-products/hnn-extension.md)

## Sources

- John R. Stallings, *On torsion-free groups with infinitely many ends*, Annals of Mathematics 88 (1968), 312–334, [DOI 10.2307/1970577](https://doi.org/10.2307/1970577).
- John R. Stallings, *Group Theory and Three-Dimensional Manifolds*, Yale Mathematical Monographs 4, Yale University Press, 1971, Chapter 5.
- M. J. Dunwoody, *Accessibility and groups of cohomological dimension one*, Proceedings of the London Mathematical Society (3) 38 (1979), 193–215, [DOI 10.1112/plms/s3-38.2.193](https://doi.org/10.1112/plms/s3-38.2.193).

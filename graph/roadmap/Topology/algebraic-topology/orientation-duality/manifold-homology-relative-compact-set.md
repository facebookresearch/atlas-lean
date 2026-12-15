# For a compact subset $A$ of a topological $n$-manifold $M$ and a commutative ring $R$: $H_i(M, M - A; R) = 0$ for $i > n$, and a section of $M_R \to M$ determines a unique class in $H_n(M, M - A; R)$ restricting to it at each point of $A$

Let $R$ be a commutative ring with identity, let $M$ be a topological $n$-manifold, and let $A \subseteq M$ be compact. Write $H_i(M \mid A; R)$ for the singular homology $H_i(M, M \setminus A; R)$, and let $M_R \to M$ be the covering space whose points over $x \in M$ are the classes $\alpha_x \in H_n(M \mid x; R)$. Then:

1. $H_i(M \mid A; R) = 0$ for every $i > n$;
2. if $x \mapsto \alpha_x$ is a continuous section of $M_R \to M$, there is exactly one class $\alpha_A \in H_n(M \mid A; R)$ such that, for every $x \in A$, the homomorphism $H_n(M \mid A; R) \to H_n(M \mid x; R)$ induced by inclusion sends $\alpha_A$ to $\alpha_x$.

## Proof sketch

The proof is one induction on $A$. For $A$ compact and convex in a chart $\mathbb{R}^n$, excision, homotopy invariance and the local homology of $\mathbb{R}^n$ at a point show that $H_i(M \mid A) \to H_i(M \mid x)$ is an isomorphism, so both claims hold. If they hold for $A$, $B$ and $A \cap B$, the relative Mayer–Vietoris sequence gives them for $A \cup B$. This covers finite unions of convex compacta in a chart. For a general compact $A$ in a chart, a relative cycle has a boundary of compact support missing $A$. So the class comes from $H_i(M \mid K)$ for a finite union $K$ of small closed balls, which settles $A$. Finally, $A$ is a finite union of compacta lying in charts, and Mayer–Vietoris finishes.

## Expansion

- Define section of a covering space (Hatcher, Section 3.3, p. 235).
- Prove that a compact subset of a topological $n$-manifold is a finite union of compact sets each contained in an open subset homeomorphic to $\mathbb{R}^n$ (Hatcher, Section 3.3, pp. 237-238).
- Prove that for a compact convex set $A \subseteq \mathbb{R}^n$ and a point $x \in A$, the homomorphism $H_i(\mathbb{R}^n, \mathbb{R}^n - A; R) \to H_i(\mathbb{R}^n, \mathbb{R}^n - \{x\}; R)$ induced by inclusion is an isomorphism for every $i$ (Hatcher, Section 3.3, pp. 237-238).
- Prove that the union of the images of the finitely many singular simplices of a singular chain in a topological space is compact (Hatcher, Section 3.3, pp. 237-238).

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Compact space](../../topological-spaces/compact-space.md)
- [Topological manifold](../../manifolds-geometric-topology/topological-manifold.md)
- [The space $M_R$ of local homology classes of a manifold, with its projection to $M$](manifold-local-homology-covering-space.md)
- [The projection $M_R \to M$ of local homology classes is a covering space](manifold-local-homology-covering-is-covering.md)
- [Relative singular homology $H_n(X, A; G)$ of a pair of spaces with coefficients in an abelian group $G$: the homology of the chain complex $(C_n(X)/C_n(A)) \otimes G$](../homology-cohomology/singular-homology/relative-homology-with-coefficients.md)

## Proof depends on

- [Excision in relative singular homology](../homology-cohomology/excision.md)
- [Homotopic maps induce the same maps on singular homology](../homology-cohomology/singular-homology/homology-homotopy-invariance.md)
- [Relative Mayer–Vietoris sequence in singular homology](../homology-cohomology/relative-mayer-vietoris.md)

## Sources

- Allen Hatcher, *Algebraic Topology*, Cambridge University Press, 2002 (online edition), [§3.3, Lemma 3.27, p. 236](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=245).

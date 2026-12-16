# Bounded cohomology of finitely presented groups is not computable

For each degree $d \ge 2$ and bound $D$, no algorithm decides from a finite presentation of a group $\Gamma$ whether $H^d_b(\Gamma; \mathbb{R})$ vanishes, has dimension at most $D$, or is large, nor whether $\Gamma$ is boundedly acyclic.

The bounded cohomology $H^*_b(\Gamma; \mathbb{R})$ of a group $\Gamma$ is the cohomology of the complex of bounded real-valued functions on $\Gamma^{n+1}$ that are invariant under the diagonal action of $\Gamma$, with the homogeneous coboundary. A group $\Gamma$ has large $n$-th bounded cohomology if $\dim_{\mathbb{R}} H^n_b(\Gamma; \mathbb{R}) \ge |\mathbb{R}|$, and is boundedly acyclic if $H^n_b(\Gamma; \mathbb{R}) = 0$ for all $n \ge 1$. Let $d \ge 2$ and $D \ge 0$ be integers. Then each of the following problems is undecidable: given a finite presentation $\langle S \mid R \rangle$, decide whether (Theorem 8.1 of the source)

1. $H^d_b(\langle S \mid R \rangle; \mathbb{R}) \cong 0$;
2. $\dim_{\mathbb{R}} H^d_b(\langle S \mid R \rangle; \mathbb{R}) \le D$;
3. $H^d_b(\langle S \mid R \rangle; \mathbb{R})$ is large;
4. $\langle S \mid R \rangle$ is boundedly acyclic.

The theorem also covers vanishing of the $d$-th $\ell^1$-homology and of its reduced version, and upper bounds on the bounded cohomological and bounded homological dimensions. For finite simplicial complexes $X$, deciding whether $H^d_b(X; \mathbb{R}) \cong 0$, whether $\dim_{\mathbb{R}} H^d_b(X; \mathbb{R}) \le D$, whether $H^d_b(X; \mathbb{R})$ is large, whether the $d$-th $\ell^1$-homology of $X$ vanishes, and whether $X$ is boundedly acyclic are undecidable as well (Corollary 8.2).

## Depends on

- [Group](../../group-basics/group.md)
- [Group action on a set](../../permutation-groups/group-actions/group-action.md)
- [Finite abstract simplicial complex](../../../Combinatorics/polytopes-simplicial-complexes/rational-homology-of-simplicial-complexes/is-simplicial-complex.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Novikov–Boone theorem (unsolvability of the word problem)](../../presentations-and-decision-problems/word-problem-for-groups/novikov-unsolvable.md)
- [Finitely presented group](../../presentations-and-decision-problems/finite-generation-and-presentation/finitely-presented-group.md)
- [Solvable word problem](../../presentations-and-decision-problems/word-problem-for-groups/word-problem-solvable.md)
- [Order of an element of a group](../../orders-and-spectra/element-orders/order-of-an-element.md)
- [Free product of monoids and groups](../../free-groups/free-products/free-product.md)
- [Amenable group (Følner condition)](../../../Geometry/geometric-group-theory/amenable-groups/is-amenable.md)
- [Trivial groups are amenable](../../../Geometry/geometric-group-theory/amenable-groups/is-amenable-of-subsingleton.md)
- [Abelian groups admit left-invariant means](../../../Geometry/geometric-group-theory/amenable-groups/invariant-means/abelian-groups-admit-invariant-means.md)
- [Free group](../../free-groups/free-group.md)
- [Direct product of two groups](../../group-basics/products-and-standard-examples/direct-product-of-groups.md)
- [Vanishing of bounded cohomology for amenable groups](foundations/vanishing-of-bounded-cohomology-for-amenable-groups.md)
- [Gromov's topological mapping theorem for bounded singular cohomology](foundations/gromov-topological-mapping-theorem.md)

## Expansion

- Define the $\ell^1$-homology $H^{\ell^1}_*(\Gamma; \mathbb{R})$ of a group $\Gamma$ with real coefficients as the homology of the chain complex $C^{\ell^1}_*(\Gamma)\mathbin{\overline\otimes_\Gamma}\mathbb{R}$, where $C^{\ell^1}_*(\Gamma)$ is the completion with respect to the $\ell^1$-norm of the simplicial resolution $C_n(\Gamma)=\bigoplus_{g\in\Gamma^{n+1}}\mathbb{R}\cdot g$, with boundary $\partial(g_0,\ldots,g_n)=\sum_{j=0}^n(-1)^j(g_0,\ldots,\widehat{g_j},\ldots,g_n)$, and $\overline\otimes$ is the projective tensor product (Fournier-Facio, Löh and Moraschini, 2024, Definition 2.1).
- Define the reduced $\ell^1$-homology of a group $\Gamma$ with real coefficients as the [quotient](../../../Algebra/modules/quotient-module.md) of the kernel of the boundary operator on that $\ell^1$-chain complex, the $\ell^1$-cycles, by the [closure](../../../Topology/topological-spaces/open-and-closed-sets/closure-of-subset.md) in the $\ell^1$-norm of the image of the boundary operator, the $\ell^1$-boundaries (Fournier-Facio, Löh and Moraschini, 2024, Remark 2.2).
- Define the $k$-th $\ell^1$-Betti number $b^{\ell^1}_k(\Gamma)$ of a group $\Gamma$ as the real dimension of its $k$-th reduced $\ell^1$-homology (Fournier-Facio, Löh and Moraschini, 2024, Definition 2.5).
- Prove that $\dim_{\mathbb{R}} H^k_b(\Gamma; \mathbb{R}) \ge b^{\ell^1}_k(\Gamma)$ for every group $\Gamma$ and every $k \ge 0$ (used without proof in Fournier-Facio, Löh and Moraschini, 2024, Proposition 2.6(1), citing C. Löh, *A note on bounded-cohomological dimension of discrete groups*, 2017, Propositions 3.2 and 3.3).
- Prove that $b^{\ell^1}_2(\Gamma) \ge \dim_{\mathbb{R}} H^2_b(\Gamma; \mathbb{R})$ for every group $\Gamma$ (used without proof in Fournier-Facio, Löh and Moraschini, 2024, Proposition 2.6(2), citing S. Matsumoto and S. Morita, *Bounded cohomology of certain groups of homeomorphisms*, 1985, Theorem 2.3 and Corollary 2.7).
- Prove that $b^{\ell^1}_{k+m}(\Gamma \times \Lambda) \ge b^{\ell^1}_k(\Gamma) \cdot b^{\ell^1}_m(\Lambda)$ for all groups $\Gamma$ and $\Lambda$ and all $k, m \ge 0$ (used without proof in Fournier-Facio, Löh and Moraschini, 2024, Proposition 2.6(3), citing C. Löh, *A note on bounded-cohomological dimension of discrete groups*, 2017, Propositions 3.2 and 3.3).
- Prove that $b^{\ell^1}_n(\Gamma) > 0$ for the fundamental group $\Gamma$ of an oriented closed connected hyperbolic $n$-manifold (used without proof in Fournier-Facio, Löh and Moraschini, 2024, Example 2.8, citing M. Gromov, *Volume and bounded cohomology*, 1982, and W. P. Thurston, *The geometry and topology of three-manifolds*, 1979).
- Prove that the $\ell^1$-homology with real coefficients of an [amenable group](../../../Geometry/geometric-group-theory/amenable-groups/is-amenable.md) vanishes in every positive degree (used without proof in Fournier-Facio, Löh and Moraschini, 2024, Construction 8.8, citing S. Matsumoto and S. Morita, *Bounded cohomology of certain groups of homeomorphisms*, 1985, Corollary 2.4).
- Prove that there are a torsion-free [finitely presented group](../../presentations-and-decision-problems/finite-generation-and-presentation/finitely-presented-group.md) $\Lambda = \langle S \mid R \rangle$ with [unsolvable word problem](../../presentations-and-decision-problems/word-problem-for-groups/word-problem-solvable.md) and algorithms sending each word $w$ over $S$ to a finite presentation $\Lambda_w$ and to a word $\overline w$ in its generators, such that $\Lambda_w \cong 1$ exactly when $w$ represents the identity of $\Lambda$, and $\overline w$ has [infinite order](../../orders-and-spectra/element-orders/order-of-an-element.md) in $\Lambda_w$ otherwise (used without proof in Fournier-Facio, Löh and Moraschini, 2024, Construction 8.7, citing J. J. Rotman, *An introduction to the theory of groups*, 1995, Lemma 12.31, and C. F. Miller III, *On group-theoretic decision problems and their classification*, 1971, Theorem 12).
- Define a group $G$ to be acylindrically hyperbolic if it acts by isometries on a hyperbolic geodesic metric space $S$ so that the limit set of $G$ in the boundary $\partial S$ has more than two points and the action is acylindrical: for every $\varepsilon>0$ there are $R,N>0$ such that whenever $x,y\in S$ satisfy $d(x,y)\ge R$, at most $N$ elements $g\in G$ satisfy both $d(x,gx)\le\varepsilon$ and $d(y,gy)\le\varepsilon$ (used without definition in Fournier-Facio, Löh and Moraschini, 2024, Construction 8.8).
- Prove that a [free product](../../free-groups/free-products/free-product.md) $A * B$ of nontrivial groups $A$ and $B$, not both of order $2$, is acylindrically hyperbolic (used without proof in Fournier-Facio, Löh and Moraschini, 2024, Construction 8.8, citing A. Minasyan and D. Osin, *Acylindrical hyperbolicity of groups acting on trees*, 2015, Corollary 2.2).
- Prove that every acylindrically hyperbolic group has large second and third bounded cohomology (used without proof in Fournier-Facio, Löh and Moraschini, 2024, Example 6.6(4), citing M. Hull and D. Osin, *Induced quasicocycles on groups with hyperbolically embedded subgroups*, 2013, and R. Frigerio, M. B. Pozzetti and A. Sisto, *Extending higher-dimensional quasi-cocycles*, 2015).
- Prove that if $\Gamma$ and $\Lambda$ are countable groups with a common amenable subgroup $A$, $d \ge 1$ and $H^d_b(\Gamma; \mathbb{R})$ is large, then $H^d_b(\Gamma *_A \Lambda; \mathbb{R})$ is large (Fournier-Facio, Löh and Moraschini, 2024, Lemma 8.10(1)).
- Prove that if $\Gamma$ and $\Lambda$ are countable groups with a common amenable subgroup $A$ and $d \ge 1$, then $b^{\ell^1}_d(\Gamma *_A \Lambda) \ge b^{\ell^1}_d(\Gamma)$ (Fournier-Facio, Löh and Moraschini, 2024, Lemma 8.10(2)).
- Define, for a torsion-free finitely presented group $\Gamma = \langle s'_1, \ldots, s'_k \mid R' \rangle$ whose generators are nontrivial, the group $W(\Gamma, \Lambda, w)$ obtained from $\Gamma$ and $k$ copies of $\Lambda_w$ by identifying $s'_j$ with $\overline w$ in the $j$-th copy (Fournier-Facio, Löh and Moraschini, 2024, Construction 8.9).
- Prove that a finite presentation of $W(\Gamma, \Lambda, w)$ can be computed from $w$ (Fournier-Facio, Löh and Moraschini, 2024, Construction 8.9).
- Prove that $W(\Gamma, \Lambda, w)$ is trivial when $w$ represents the identity of $\Lambda$ (Fournier-Facio, Löh and Moraschini, 2024, Construction 8.9).
- Prove that $W(\Gamma, \Lambda, w)$ is a proper iterated amalgamated product over $\mathbb{Z}$ when $w$ does not represent the identity of $\Lambda$ (Fournier-Facio, Löh and Moraschini, 2024, Construction 8.9).
- Prove that for $d \ge 4$, finite presentations with nontrivial generators of the [free group](../../free-groups/free-group.md) $F_2$ of rank $2$ and of the fundamental group $\Gamma$ of an oriented closed connected hyperbolic $(d-2)$-manifold, and $w$ not representing the identity of $\Lambda$, the [direct product](../../group-basics/products-and-standard-examples/direct-product-of-groups.md) $W(F_2, \Lambda, w) \times W(\Gamma, \Lambda, w)$ has $b^{\ell^1}_d \ge |\mathbb{R}|$ (Fournier-Facio, Löh and Moraschini, 2024, proof of Theorem 8.1).
- Prove that for $\Gamma$ the fundamental group of an oriented closed connected hyperbolic $3$-manifold, with a finite presentation whose generators are nontrivial, and $w$ not representing the identity of $\Lambda$, $b^{\ell^1}_3(W(\Gamma, \Lambda, w)) > 0$ (not covered in Fournier-Facio, Löh and Moraschini, 2024, proof of Theorem 8.1).
- Define a Markov property of finitely presentable groups as a class $P$ of finitely presentable groups that is closed under isomorphism and nonempty, and such that some finitely presentable group is not isomorphic to a [subgroup](../../group-basics/subgroup.md) of any element of $P$ (Fournier-Facio, Löh and Moraschini, 2024, Definition 8.3).
- Prove that for every Markov property $P$ of finitely presentable groups it is undecidable whether a given finite presentation defines a group in $P$ (used without proof in Fournier-Facio, Löh and Moraschini, 2024, Theorem 8.4, citing J. J. Rotman, *An introduction to the theory of groups*, 1995, Theorem 12.32).
- Define the bounded cohomological dimension $\operatorname{cd}_b\Gamma\in\mathbb{N}\cup\{\infty\}$ of a group $\Gamma$ as the supremum of the $n\in\mathbb{N}$ for which $H^n_b(\Gamma;V)\ne 0$ for some Banach $\Gamma$-module $V$ (Fournier-Facio, Löh and Moraschini, 2024, Definition A.1).
- Define the bounded homological dimension $\operatorname{hd}_b\Gamma\in\mathbb{N}\cup\{\infty\}$ of a group $\Gamma$ as the supremum of the $n\in\mathbb{N}$ for which $H^{\ell^1}_n(\Gamma;V)\ne 0$ for some Banach $\Gamma$-module $V$ (Fournier-Facio, Löh and Moraschini, 2024, Definition A.1).
- Prove that for every $D \ge 0$ the finitely presentable groups $\Gamma$ with $\operatorname{cd}_b \Gamma \le D$ form a Markov property (Fournier-Facio, Löh and Moraschini, 2024, Lemma 8.5(1)).
- Prove that for every $D \ge 0$ the finitely presentable groups $\Gamma$ with $\operatorname{hd}_b \Gamma \le D$ form a Markov property (Fournier-Facio, Löh and Moraschini, 2024, Lemma 8.5(2)).
- Prove that there is an algorithm sending each finite presentation $\langle S \mid R \rangle$ to a connected finite simplicial complex whose fundamental group is isomorphic to $\langle S \mid R \rangle$ (stated without proof in Fournier-Facio, Löh and Moraschini, 2024, proof of Corollary 8.2).
- Prove that the $\ell^1$-homology with real coefficients of a connected finite simplicial complex is isomorphic to that of its fundamental group (used without proof in Fournier-Facio, Löh and Moraschini, 2024, proof of Corollary 8.2, citing C. Löh, *Isomorphisms in $\ell^1$-homology*, 2008, Corollary 5.2).

## Sources

- F. Fournier-Facio, C. Loeh and M. Moraschini, "Bounded cohomology of finitely presented groups: vanishing, non-vanishing, and computability", Annali della Scuola Normale Superiore di Pisa, Classe di Scienze (5) (2024), 1169–1202, https://doi.org/10.2422/2036-2145.202201_003; read in arXiv:2106.13567v3 (Theorem 8.1, Corollary 8.2, Theorem 8.4, Constructions 8.7 to 8.9, Lemma 8.10, Remark 2.7, Proposition 2.6, Example 2.8 and Example 6.6 of arXiv:2106.13567v3).

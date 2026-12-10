# Spherical Hecke algebra and convolution structure

For a unimodular $\ell$-group $G$ and compact open subgroup $K$, the spherical Hecke algebra $\mathcal{H}(G, K) = C_c^\infty(K \backslash G / K)$ is an associative unital $\mathbb{C}$-algebra under Haar convolution that acts naturally on $K$-fixed vectors of every smooth representation of $G$.

Let $G$ be a unimodular $\ell$-group (a locally compact Hausdorff totally disconnected topological group admitting a neighbourhood basis of compact open subgroups, such as $\mathbf{G}(F)$ for a connected reductive group $\mathbf{G}$ over a non-archimedean local field $F$). Fix a compact open subgroup $K \subset G$, and normalize the bi-invariant Haar measure $dg$ on $G$ so that $\mathrm{vol}_{dg}(K) = 1$.

**Definition (Spherical Hecke algebra).** The **Hecke algebra** of $(G, K)$ (called the **spherical Hecke algebra** when $K$ is a hyperspecial or special maximal compact open subgroup of a reductive group) is the $\mathbb{C}$-vector space

$$\mathcal{H}(G, K) = C_c^\infty(K \backslash G / K)$$

of compactly supported functions $f \colon G \to \mathbb{C}$ satisfying $f(k_1 g k_2) = f(g)$ for all $k_1, k_2 \in K$ and $g \in G$. Because $K$ is open and compact, $\mathcal{H}(G, K)$ has a $\mathbb{C}$-vector-space basis given by the indicator functions $\mathbf{1}_{K g K}$ of the double cosets $K g K \in K \backslash G / K$, and each double coset is a finite disjoint union of left $K$-cosets $g_i K$ (since $K g K$ is compact and $K$ is open).

**Convolution product and module action.**

1. For $f_1, f_2 \in \mathcal{H}(G, K)$, the convolution

    $$(f_1 * f_2)(g) = \int_G f_1(x)\,f_2(x^{-1} g)\,dx$$

    is a finite sum (if $f_1 = \sum_i c_i \mathbf{1}_{g_i K}$, then $(f_1 * f_2)(g) = \sum_i c_i f_2(g_i^{-1} g)$) and makes $\mathcal{H}(G, K)$ an associative unital $\mathbb{C}$-algebra with multiplicative identity $e_K = \mathbf{1}_K$.
2. For any smooth representation $(\pi, V)$ of $G$, the operator

    $$\pi(f)v = \int_G f(g)\,\pi(g)v\,dg, \qquad f \in \mathcal{H}(G, K),\; v \in V,$$

    projects $V$ into the $K$-fixed subspace $V^K$, vanishes on $\ker \pi(e_K)$, and equips $V^K$ with a left $\mathcal{H}(G, K)$-module structure. Moreover, if $V$ is irreducible and $V^K \ne \{0\}$, then $V^K$ is a simple $\mathcal{H}(G, K)$-module.
3. **Gelfand's commutativity criterion.** If there exists a continuous anti-involution $\tau \colon G \to G$ ($\tau(g_1 g_2) = \tau(g_2)\tau(g_1)$, $\tau^2 = \mathrm{id}$) such that $\tau(K) = K$ and $\tau(K g K) = K g K$ for every $g \in G$, then $\mathcal{H}(G, K)$ is commutative, and hence every irreducible admissible representation $(\pi, V)$ with $V^K \ne \{0\}$ satisfies $\dim_{\mathbb{C}} V^K = 1$.

Normalization condition: the requirement $\mathrm{vol}_{dg}(K) = 1$ is essential for $\mathbf{1}_K$ to be the multiplicative identity ($e_K * e_K = \mathrm{vol}(K)\,e_K$); with another Haar measure $\mu$, the identity is $\mu(K)^{-1}\mathbf{1}_K$.

## Depends on

- [Smooth and admissible representations of p-adic groups](../representations-of-p-adic-reductive-groups/smooth-representations-of-p-adic-groups.md), for $\ell$-groups and smooth and admissible representations
- [Hecke-algebra corners of smooth representations and independence of their characters](../representations-of-p-adic-reductive-groups/hecke-algebra-corners-and-character-independence.md), for Hecke-algebra corners $V^K$ and simplicity of $V^K$ for irreducible $V$
- [Haar measure](../../../MeasureTheory/haar-measure/is-haar-measure.md), for normalized Haar measure on unimodular locally compact groups

## Proof depends on

- [Hecke-algebra corners of smooth representations and independence of their characters](../representations-of-p-adic-reductive-groups/hecke-algebra-corners-and-character-independence.md), for the correspondence between irreducible representations with $V^K \ne 0$ and simple $\mathcal{H}(G, K)$-modules
- [Haar measure](../../../MeasureTheory/haar-measure/is-haar-measure.md), for associativity of Haar convolution and Fubini's theorem on finite sums
- [Smooth and admissible representations of p-adic groups](../representations-of-p-adic-reductive-groups/smooth-representations-of-p-adic-groups.md), for smooth stabilizers and admissibility

## Sources

- P. Cartier, "Representations of p-adic groups: a survey", Proc. Sympos. Pure Math. 33, Part 1, AMS, 1979, pp. 111–155, §1.5 and §4.1 ([AMS](https://www.ams.org/books/pspum/033.1/)).
- B. H. Gross, "On the Satake isomorphism", in *Galois Representations in Arithmetic Algebraic Geometry*, London Math. Soc. Lecture Note Ser. 254, Cambridge University Press, 1998, pp. 223–237, §2 ([DOI](https://doi.org/10.1017/CBO9780511662010.006)).
- D. Bump, *Automorphic Forms and Representations*, Cambridge University Press, 1997, §4.6 (Spherical representations, commutativity of the Hecke algebra) ([DOI](https://doi.org/10.1017/CBO9780511609572)).

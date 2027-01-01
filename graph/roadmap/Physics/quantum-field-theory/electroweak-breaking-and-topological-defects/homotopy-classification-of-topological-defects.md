# Vacuum manifold and the homotopy classification of topological defects

When a symmetry $G$ breaks to the stabilizer $H$ of a vacuum and the minima of the potential form a single $G$-orbit, the vacuum manifold is $G/H$. Wall sectors record the path components on the two sides. Strings, monopoles and textures are classified by free homotopy classes of maps from $S^1$, $S^2$ and $S^3$, respectively. In particular, string sectors in one path component correspond to conjugacy classes in its $\pi_1$. For path-connected $G$, $\pi_2(G/H) \cong \ker(\pi_1(H) \to \pi_1(G))$ when $\pi_2(G) = 0$.

**Vacuum manifold.** Let $G$ be a compact Lie group acting linearly on a finite-dimensional real vector space $\mathcal{V}$, and let $V : \mathcal{V} \to [0, \infty)$ be a continuous $G$-invariant potential with nonempty zero set $\mathcal{M} = V^{-1}(0)$. Assume that $G$ acts transitively on $\mathcal{M}$, fix $\phi_0 \in \mathcal{M}$ and let $H = \{g \in G : g\phi_0 = \phi_0\}$, a closed subgroup. The **vacuum manifold** is $\mathcal{M}$; the map $gH \mapsto g\phi_0$ is a $G$-equivariant diffeomorphism $G/H \cong \mathcal{M}$. The quotient map $G \to G/H$ is a smooth principal $H$-bundle, hence a [Serre fibration](../../../Topology/algebraic-topology/homotopy-theory/serre-fibration.md) with fibre $H$.

**Defect sectors.** Let $\phi : \mathbb{R}^d \setminus C \to \mathcal{V}$ be a continuous field, smooth off a compact or linear core $C$, that by assumption takes values in $\mathcal{M}$ whenever $\operatorname{dist}(x, C) \ge R_0$ for some finite $R_0$. A defect of **codimension** $k \in \{1, 2, 3\}$ is a core $C$ of dimension $d - k$ (a hyperplane, a line, a point when $d = 3$); its **topological sector** is the free homotopy class $[\phi|_{S}] \in [S^{k-1}, \mathcal{M}]$, where a $k$-plane transverse to $C$ is fixed whose sufficiently large spheres centred on $C$ lie in $\{\operatorname{dist}(x, C) \ge R_0\}$, and $S \cong S^{k-1}$ is one of these spheres, so that $\phi$ takes values in $\mathcal{M}$ on it (for $k = 1$, $S^0$ is a pair of points on opposite sides of the wall). For $d = 3$ and $k = 0$, a **texture** is a field $\phi : \mathbb{R}^3 \to \mathcal{M}$ with a limit $\phi(\infty)$ at infinity, so a map $S^3 = \mathbb{R}^3 \cup \{\infty\} \to \mathcal{M}$, and its sector is its free homotopy class in $[S^3, \mathcal{M}]$. The sector is unchanged by continuous deformations of $\phi$ through such fields that induce a continuous homotopy of the boundary maps into $\mathcal{M}$ at infinity (including continuity at the compactification point for textures), and:

1. **Domain walls** ($k = 1$): the sector is the pair of path components of $\mathcal{M}$ met on the two sides, an element of $\pi_0(\mathcal{M}) \times \pi_0(\mathcal{M})$; nontrivial walls occur only if $\pi_0(\mathcal{M})$ has at least two elements.
2. **Strings and vortices** ($k = 2$), **monopoles** ($k = 3$) and **textures**: for $\mathcal{M}$ path connected and $n \ge 1$, the free homotopy classes $[S^n, \mathcal{M}]$ are in bijection with the orbits of the action of $\pi_1(\mathcal{M}, \phi_0)$ on the [homotopy group](../../../Topology/algebraic-topology/homotopy-theory/higher-homotopy-groups/homotopy-group.md) $\pi_n(\mathcal{M}, \phi_0)$; they are the elements of $\pi_n(\mathcal{M}, \phi_0)$ when $\mathcal{M}$ is simply connected, and the conjugacy classes of $\pi_1(\mathcal{M}, \phi_0)$ when $n = 1$. Strings correspond to $n = 1$, monopoles to $n = 2$, textures to $n = 3$.

**Exact sequence.** The [long exact homotopy sequence](../../../Topology/algebraic-topology/stable-homotopy-theory/unstable-to-stable-and-serre-finiteness/fibration-homotopy-long-exact-sequence.md) of the fibration $H \to G \to G/H$ gives, for $G$ path connected:

- if $\pi_1(G) = 0$, then $\pi_1(G/H) \cong \pi_0(H)$, the group $H / H_0$ of components of $H$;
- if $\pi_2(G) = 0$, then $\pi_2(G/H) \cong \ker\big(\pi_1(H) \to \pi_1(G)\big)$, induced by the inclusion $H \hookrightarrow G$; in particular $\pi_2(G/H) \cong \pi_1(H)$ when also $\pi_1(G) = 0$.

Examples: $\mathrm{U}(1) \to \{1\}$ gives $\mathcal{M} = S^1$ and strings with $\pi_1(S^1) \cong \mathbb{Z}$; $\mathrm{SU}(2) \to \mathrm{U}(1)$ gives $\mathcal{M} = S^2$ and monopoles with $\pi_2(S^2) \cong \pi_1(\mathrm{U}(1)) \cong \mathbb{Z}$; $\mathrm{SU}(2) \to \{1\}$ gives $\mathcal{M} = S^3$ and textures with $\pi_3(S^3) \cong \mathbb{Z}$.

## Depends on

- [Homotopy group π_n(X, x_0)](../../../Topology/algebraic-topology/homotopy-theory/higher-homotopy-groups/homotopy-group.md)
- [Serre fibrations](../../../Topology/algebraic-topology/homotopy-theory/serre-fibration.md)
- [Long exact sequence of homotopy groups of a Serre fibration](../../../Topology/algebraic-topology/stable-homotopy-theory/unstable-to-stable-and-serre-finiteness/fibration-homotopy-long-exact-sequence.md)

## Proof depends on

- [Homotopy group π_n(X, x_0)](../../../Topology/algebraic-topology/homotopy-theory/higher-homotopy-groups/homotopy-group.md)
- [Serre fibrations](../../../Topology/algebraic-topology/homotopy-theory/serre-fibration.md)
- [Long exact sequence of homotopy groups of a pair](../../../Topology/algebraic-topology/homotopy-theory/higher-homotopy-groups/homotopy-les-pair.md)
- [Long exact sequence of homotopy groups of a Serre fibration](../../../Topology/algebraic-topology/stable-homotopy-theory/unstable-to-stable-and-serre-finiteness/fibration-homotopy-long-exact-sequence.md)

## Sources

- A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002 (author's online edition), §4.2, Theorem 4.41 and Proposition 4.48, and §4.A, Proposition 4A.2.
- N. Manton and P. Sutcliffe, *Topological Solitons*, Cambridge University Press, 2004, Chapter 3 (not read; unverified).
- R. Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*, Jonathan Cape, 2004, Chapter 28 (not read; unverified).

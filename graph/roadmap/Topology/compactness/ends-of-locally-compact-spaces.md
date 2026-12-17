# Ends of locally compact spaces

Remove a compact set from the real line and look at the components that still run to infinity. Removing a larger compact set refines what you see. An **end** is a choice of one such component after *every* compact set has been removed, consistent under these refinements.

Let $X$ be a Hausdorff space in which every point has a compact neighbourhood. For each compact $K\subseteq X$, give the following set the discrete topology:

$$
D_K=\{C:C\text{ is a connected component of }X\setminus K
                 \text{ and }\overline C^{\,X}\text{ is not compact}\}.
$$

The closure is taken in $X$, not in $X\setminus K$. For example, deleting $1$ from the ray $[0,\infty)$ leaves two components. The component $[0,1)$ is noncompact in its own right, but its closure in the ray is compact; only $(1,\infty)$ belongs to $D_{\{1\}}$.

If $K\subseteq L$, a component in $D_L$ lies in a unique component of $X\setminus K$, and this component belongs to $D_K$. This gives a map $p_{KL}:D_L\to D_K$. The **space of ends** is the inverse limit

$$
\operatorname{Ends}(X)=
\left\{(C_K)_K\in\prod_K D_K : p_{KL}(C_L)=C_K\text{ whenever }K\subseteq L\right\}
$$

with the subspace topology of the product. If $X$ is compact, there are no ends.

**Why there are only finitely many choices at each stage.**

**Theorem.** If $X$ is also path-connected and locally connected, then $D_K$ is finite for every compact $K\subseteq X$, and $\operatorname{Ends}(X)$ is compact. No countability hypothesis is needed.

**When a sequence of compact sets suffices.**

Suppose $X$ has a **compact exhaustion**: compact sets $K_n$, indexed by $n\geq 0$, with $K_n\subseteq\operatorname{int}K_{n+1}$ and $\bigcup_n K_n=X$. The interiors then cover $X$, so each compact $K$ is contained in some $K_n$. An arbitrary countable compact cover need not itself be cofinal in this way. For a locally compact Hausdorff space, however, σ-compactness guarantees that a compact exhaustion can be chosen.

Restriction to the $K_n$ identifies the end space homeomorphically with the sequences $C_n\in D_{K_n}$ satisfying $C_{n+1}\subseteq C_n$.

For example, the exhaustion of $\mathbb R$ by $[-n,n]$ gives two coherent tails, hence two discrete ends. In $\mathbb R^d$ for $d\geq2$, the exterior of each closed ball is connected and unbounded, giving one end. For a use of the same construction in surface classification, see [Which ends carry genus?](../manifolds-geometric-topology/classification-of-surfaces/which-ends-carry-genus.md).

**Which spaces occur as end spaces?**

**Realisation (Paulin, E.53).** Every compact totally disconnected metric space $Z$ is homeomorphic to the space of ends of some Hausdorff space $X$ with a compact exhaustion.

**The binary tree (Paulin, E.52).** In the binary tree, in which a word $u$ is joined to each of $u0$ and $u1$, the infinite words give the ends, with their usual Cantor topology.

## Expansion

- Construct the compact-indexed system of surviving components and identify its clopen coordinate neighbourhoods.
- Separate the finite-stage theorem from its compactness consequence: show that every surviving component meets the compact frontier, then apply compactness of an inverse limit of finite discrete spaces.
- Compare the full system with a cofinal compact exhaustion by giving the continuous inverse to restriction.
- For a prescribed compact totally disconnected metric space, prove the existence of a Hausdorff space with a compact exhaustion whose end space is homeomorphic to it (E.53).

## Depends on

- [Hausdorff space](../general-topology/hausdorff-separation/hausdorff-space.md)
- [Compact space](../topological-spaces/neighbourhood-filters-and-limits/compact-space.md)
- [Inverse limit as compatible tuples](../general-topology/inverse-limits-of-topological-spaces/carrier.md)
- [Product topology](../topological-spaces/subspace-quotient-and-dependent-product-topologi/product-topology.md)
- [Closure of a subset](../topological-spaces/open-and-closed-sets/closure-of-subset.md)
- [Subspace topology](../topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md)
- [Homeomorphism](../topological-spaces/homeomorphism.md)

## Proof depends on

- [A closed subset of a compact space is compact](closed-subset-compact.md)
- [The inverse limit of compact Hausdorff spaces is compact](../general-topology/inverse-limits-of-topological-spaces/is-compact-carrier.md)
- [The distance to a set is 1-Lipschitz](../metric-spaces/distance-to-a-set.md)
- [The distance to a nonempty set vanishes exactly on its closure](../metric-spaces/distance-to-a-set-vanishes-exactly-on-the-closure.md)
- [Interior of a subset](../topological-spaces/open-and-closed-sets/interior-of-subset.md)
- [Boundary of a subset](../topological-spaces/open-and-closed-sets/boundary-of-subset.md)

## Sources

- Frédéric Paulin, *Topologie, analyse et calcul différentiel*, ENS, preliminary 2008–09 edition: [§4.5, pp. 132–136](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_analyseI.pdf#page=132), Propositions 4.23–4.24 and Exercises E.52–53, for the definition, the finiteness and compactness theorem, the exhaustion description and the realisation problem; [§4.7, Schème E.50, p. 137](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_analyseI.pdf#page=137), for compact neighbourhoods of a compact set.
- For comparison: G. Domat, H. Hoganson and S. Kwak, [*Generating sets and algebraic properties of pure mapping class groups of infinite graphs*](https://doi.org/10.5802/ahl.238), *Annales Henri Lebesgue* 8 (2025), 373–416, [§2.1, pp. 380–381](https://ahl.centre-mersenne.org/item/10.5802/ahl.238.pdf#page=8), [Definition 2.8, p. 383](https://ahl.centre-mersenne.org/item/10.5802/ahl.238.pdf#page=11) and [§3.4, p. 394](https://ahl.centre-mersenne.org/item/10.5802/ahl.238.pdf#page=22).
- For comparison: Bruce Hughes, [*Trees and ultrametric spaces: a categorical equivalence*](https://doi.org/10.1016/j.aim.2003.11.008), *Advances in Mathematics* 189 (2004), [§6, Theorem 6.3 and Proposition 6.4](https://math.vanderbilt.edu/hughescb/Publications/2004_Trees.pdf#page=22), which concern rooted ray spaces.

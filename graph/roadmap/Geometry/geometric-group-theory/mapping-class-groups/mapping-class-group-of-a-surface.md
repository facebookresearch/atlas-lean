# Mapping class group of an orientable surface

The mapping class group $\mathrm{Mod}(S)$ of a connected orientable surface $S$ of finite type is the group of isotopy classes of orientation-preserving homeomorphisms of $S$ fixing the boundary pointwise (modulo isotopies fixing the boundary pointwise).

Let $S = S_{g, n, b}$ be a connected orientable surface of finite type with genus $g \ge 0$, $n \ge 0$ punctures (or marked points), and $b \ge 0$ compact boundary components (writing $S_g = S_{g, 0, 0}$ for the closed surface of genus $g$ and $S_{g, n} = S_{g, n, 0}$).

**Definition (Mapping class group — Farb–Margalit, Section 2.1).**

1. Let $\operatorname{Homeo}^+(S, \partial S)$ denote the group of orientation-preserving homeomorphisms $f : S \to S$ restricting to the identity on $\partial S$ (preserving the set of punctures as a set), equipped with the compact-open topology, and let $\operatorname{Homeo}_0(S, \partial S)$ be the connected component of the identity (homeomorphisms isotopic to $\mathrm{id}_S$ through homeomorphisms fixing $\partial S$ pointwise). The **mapping class group** of $S$ is the quotient group

    $$
    \mathrm{Mod}(S) = \pi_0\bigl(\operatorname{Homeo}^+(S, \partial S)\bigr) = \operatorname{Homeo}^+(S, \partial S) / \operatorname{Homeo}_0(S, \partial S).
    $$

2. The **extended mapping class group** $\mathrm{Mod}^{\pm}(S)$ allows orientation-reversing homeomorphisms (containing $\mathrm{Mod}(S)$ as an index-$2$ subgroup when $\partial S = \emptyset$).
3. The **pure mapping class group** $\mathrm{PMod}(S) \trianglelefteq \mathrm{Mod}(S)$ is the finite-index subgroup fixing each puncture individually (fitting into $1 \to \mathrm{PMod}(S) \to \mathrm{Mod}(S) \to S_n \to 1$).

By the Baer–Epstein theorem (Farb–Margalit, Section 1.4), for compact surfaces $\mathrm{Mod}(S)$ is equivalently defined using diffeomorphisms up to smooth isotopy, or (for closed surfaces $S_g$ with $g \ge 1$) homeomorphisms up to homotopy.

## Depends on

- [Classification of closed surfaces](../../../Topology/manifolds-geometric-topology/classification-of-surfaces/classification-of-surfaces.md)
- [Group isomorphism](../../../GroupTheory/group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md)

## Proof depends on

None.

## Sources

- Benson Farb and Dan Margalit, *A Primer on Mapping Class Groups*, Princeton Mathematical Series 49, Princeton University Press, 2012, [publisher catalog](https://press.princeton.edu/books/hardcover/9780691147949/a-primer-on-mapping-class-groups), Chapter 1 (Section 1.4) and Chapter 2 (Section 2.1).

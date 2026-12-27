# Hurewicz theorem for (n−1)-connected spaces, n ≥ 2

Let $n \ge 2$ and let $X$ be an $(n-1)$-connected space: $X$ is nonempty and path-connected, and $\pi_i(X, x_0) = 0$ for $1 \le i \le n-1$ and every $x_0 \in X$. Then the reduced singular homology groups satisfy $\tilde H_i(X) = 0$ for all $i < n$. Moreover, for every $x_0 \in X$ the Hurewicz map $h\colon \pi_n(X, x_0) \to H_n(X)$ is a group isomorphism. This map sends the class of a based map $f\colon (S^n, s_0) \to (X, x_0)$ to $f_*(\alpha)$, for a fixed generator $\alpha$ of $H_n(S^n) \cong \mathbb{Z}$.

## Proof sketch

Replacing $\alpha$ by $-\alpha$ replaces $h$ by $-h$, so the conclusions do not depend on the choice of $\alpha$. Take $\alpha = \alpha_n$, where the generators $\alpha_k$ of $H_k(S^k)$ and $\beta_k$ of $H_k(D^k, S^{k-1})$, $k \ge 1$, are chosen compatibly with the maps $c_k$ that define $j_*$, as in the naturality of the Hurewicz maps, and use them for all absolute and relative Hurewicz maps below; with these choices the squares used below commute exactly. By CW approximation, the fact that weak homotopy equivalences induce isomorphisms on integral homology, and naturality of the Hurewicz maps, we may take $X$ to be a CW complex, and by the cell reduction for $(n-1)$-connected CW complexes one whose $(n-1)$-skeleton is the basepoint. Cellular homology gives $\tilde H_i(X) = 0$ for $i < n$. The pair $(X, X^{n+1})$ is $(n+1)$-connected, as all its cells have dimension at least $n + 2$ (cellular approximation), so $X^{n+1} \hookrightarrow X$ is bijective on $\pi_n$; it is bijective on $H_n$ because cellular homology in degree $n$ only involves cells of dimension at most $n + 1$. So take $X = X^{n+1}$. Then $X^n$ is a wedge of $n$-spheres and $X/X^n$ a wedge of $(n+1)$-spheres. The pair $(X, X^n)$ is $n$-connected and $H_n(X, X^n) = 0$, so the long exact sequences of the pair give exact rows $\pi_{n+1}(X, X^n) \to \pi_n(X^n) \to \pi_n(X) \to 0$ and $H_{n+1}(X, X^n) \to H_n(X^n) \to H_n(X) \to 0$. The relative and absolute Hurewicz maps form the vertical maps, and the squares commute by naturality. The vertical map at $\pi_n(X^n)$ is an isomorphism: for $n \ge 2$, $\pi_n$ of a wedge of $n$-spheres is free abelian on the classes of the summand inclusions, $H_n$ of the wedge is free abelian on the images of the fundamental classes of the summands (homology of spheres and of wedge sums), and the Hurewicz homomorphism sends each inclusion class to the corresponding image. At $\pi_{n+1}(X, X^n)$: since $(X, X^n)$ is $n$-connected and $X^n$ is $(n-1)$-connected, the quotient comparison for CW pairs makes $\pi_{n+1}(X, X^n) \to \pi_{n+1}(X/X^n)$ an isomorphism, as $n + 1 \le 2n - 1$ for $n \ge 2$. Also $H_{n+1}(X, X^n) \to \tilde H_{n+1}(X/X^n)$ is an isomorphism, because a CW pair with nonempty subcomplex is a good pair. By naturality under the quotient map, the relative Hurewicz map there is identified with the absolute Hurewicz map of the wedge $X/X^n$ of $(n+1)$-spheres, which is a homomorphism and an isomorphism by the same argument in degree $n + 1$. Appending zeros to both rows, the five lemma shows that the Hurewicz map $\pi_n(X) \to H_n(X)$ is an isomorphism.

## Depends on

- [n-connected space: a nonempty space X with π_i(X, x_0) = 0 for 0 ≤ i ≤ n and every basepoint x_0](../../homotopy-theory/higher-homotopy-groups/n-connected-space.md)
- [Reduced homology groups H̃_n(X) of a nonempty space, from the augmented singular chain complex](../singular-homology/reduced-homology.md)
- [Hurewicz map h: π_n(X, x_0) → H_n(X), sending the class of f: S^n → X to f_*(α) for a fixed generator α of H_n(S^n)](hurewicz-map.md)

## Proof depends on

- [Homotopy groups of a connected CW pair and of its quotient](../../homotopy-theory/higher-homotopy-groups/cw-pair-quotient-homotopy-isomorphism.md)
- [The homology of a good pair is the reduced homology of its quotient](../singular-homology/good-pair-quotient-homology.md)
- [Long exact sequence of a pair in singular homology](../singular-homology/homology-long-exact-sequence-pair.md)
- [Long exact sequence of homotopy groups of a pair](../../homotopy-theory/higher-homotopy-groups/homotopy-les-pair.md)
- [Naturality of the Hurewicz maps](hurewicz-map-naturality.md)
- [Relative Hurewicz map](relative-hurewicz-map.md)
- [A weak homotopy equivalence induces isomorphisms on singular homology with any coefficients](../singular-homology/weak-equivalence-homology-isomorphism.md)
- [Cellular approximation theorem: every map of CW complexes is homotopic to a cellular map, by a homotopy that is stationary on any subcomplex on which the map is already cellular](../../homotopy-theory/cellular-approximation-theorem.md)
- [Cellular chains compute singular homology](../cellular-homology.md)
- [An $(n-1)$-connected CW complex is homotopy equivalent to a CW complex with a single $0$-cell and no cells of dimensions $1$ through $n-1$](../../homotopy-theory/higher-homotopy-groups/connected-cw-complex-cell-reduction.md)
- [CW approximation: for every space X there are a CW complex Z and a weak homotopy equivalence Z → X](../../homotopy-theory/higher-homotopy-groups/cw-approximation-theorem.md)
- [A CW pair $(X, A)$, with $A$ a nonempty subcomplex of the CW complex $X$, is a good pair: $A$ is closed and is a deformation retract of a neighborhood of it in $X$](../singular-homology/cw-pair-good-pair.md)
- [A CW pair (X, A) in which every cell of X − A has dimension greater than n is n-connected](../../homotopy-theory/higher-homotopy-groups/cw-pair-high-cells-connected.md)
- [For a nonempty CW complex $X$ and $n \ge 1$, the quotient $X^n/X^{n-1}$ is homeomorphic to a wedge of $n$-spheres, one for each $n$-cell, via the characteristic maps](../singular-homology/cw-skeleta-quotient-wedge-of-spheres.md)
- [The five lemma in an abelian category](../../../../CategoryTheory/homological-algebra/complexes-and-homology/exact-sequences-and-diagram-lemmas/the-five-lemma-in-an-abelian-category/statement.md)
- [Homology groups of spheres](../singular-homology/homology-of-spheres.md)
- [For $n \ge 1$ and a pointed space $(X, x_0)$, the Hurewicz map $h\colon \pi_n(X, x_0) \to H_n(X)$ is a group homomorphism](hurewicz-map-homomorphism.md)
- [For n ≥ 2, the homotopy group π_n of a wedge of n-spheres is free abelian, with basis the classes of the inclusions of the wedge summands](../../homotopy-theory/homotopy-groups-of-spheres/pi-n-wedge-of-n-spheres-free-abelian.md)
- [Reduced homology of a wedge sum: for pointed spaces whose basepoints are closed and are deformation retracts of neighbourhoods, the inclusions induce an isomorphism $\bigoplus_\alpha \tilde H_n(X_\alpha) \cong \tilde H_n(\bigvee_\alpha X_\alpha)$](../singular-homology/reduced-homology-wedge-sum.md)
- [Functoriality of the homomorphisms induced on relative singular homology with coefficients in an abelian group $G$: for maps of pairs $f\colon (X, A) \to (Y, B)$ and $g\colon (Y, B) \to (Z, C)$, $(g \circ f)_* = g_* \circ f_*$ and $(\mathrm{id}_{(X,A)})_* = \mathrm{id}$](../singular-homology/relative-homology-induced-homomorphism-functorial.md)
- [Map $f_*\colon \pi_n(X, A, x_0) \to \pi_n(Y, B, f(x_0))$ induced on relative homotopy groups by a map of pairs $f\colon (X, A) \to (Y, B)$, $[g] \mapsto [f \circ g]$, a homomorphism for $n \ge 2$](../../homotopy-theory/higher-homotopy-groups/relative-homotopy-induced-map.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press, 2002, Theorems 4.32 and 4.37.

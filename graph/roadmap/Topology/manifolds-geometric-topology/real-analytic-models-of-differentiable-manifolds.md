# Real-analytic models of differentiable manifolds

Can a manifold whose changes of coordinates are only once differentiable be described by a real-analytic atlas?

Manifolds are finite-dimensional, real, Hausdorff and second-countable, without boundary, and $\omega$ denotes real-analytic regularity. Let $k\le k'$ in $(\mathbb N\setminus\{0\})\cup\{\infty,\omega\}$. Every $C^k$ manifold is $C^k$-diffeomorphic to a $C^{k'}$ manifold. If two $C^{k'}$ manifolds are $C^k$-diffeomorphic, then they are $C^{k'}$-diffeomorphic.

## Expansion

Derived here, not stated by the cited sources. Equivalently, a $C^k$ structure on a manifold $M$ admits a compatible $C^{k'}$ structure: forgetting the extra regularity gives back the original maximal $C^k$ atlas. The change is in the choice of charts: the old transition functions do not acquire derivatives they did not have. In the second statement, the given $C^k$ diffeomorphism need not be the $C^{k'}$ one. Neither statement requires compactness. The first starts at $k=1$: a topological atlas in arbitrary dimension is not enough.

**Choosing better charts.** By the statement, there is a $C^k$ diffeomorphism $a:M\to A$ onto a real-analytic manifold $A$. Pull back the analytic charts of $A$ by $a$. The transported charts have analytic transitions because $a$ cancels out of each transition. They are $C^k$-compatible with the old charts because **both** $a$ and $a^{-1}$ are $C^k$. These transported charts cover $M$, so their maximal $C^k$ enlargement is the old atlas. To obtain an intermediate order $k'$, enlarge the transported atlas at order $k'$ instead. An already analytic manifold needs no change.

What this needs is a diffeomorphism onto an **analytic** manifold, not just a smooth embedding: merely projecting a smooth embedding into fewer coordinates would not make its image analytic.

**Choosing a better map.** Start with analytic manifolds $A,B$ and a $C^1$ diffeomorphism $f:A\to B$. This time their analytic structures are **prescribed**. Use Grauert's embedding theorem to realise both as properly embedded *analytic* submanifolds of Euclidean spaces, by maps analytic for those structures. Whitney's approximation theorem for such submanifolds now produces analytic maps into $B$ arbitrarily close to $f$ through order one. Its error bound is a positive continuous function of the source point; a single approximation on one compact set would not suffice.

Here is why that freedom preserves invertibility. Work on corresponding connected components, and choose a complete Riemannian metric on the target. Require the first jets to stay in the open set of invertible derivatives. Require the values to be within distance one of $f(x)$ and close enough to join $f(x)$ to the approximating value $g(x)$ continuously by a short geodesic. Both requirements permit a positive continuous tolerance, by shrinking in charts on a locally finite cover. The bound of one makes $g$ proper: the inverse image of a compact $K$ is closed in the compact set $f^{-1}(\{y:d(y,K)\le 1\})$. Completeness in finite dimension makes this closed neighbourhood compact. Thus $g$ is a proper local diffeomorphism. Its image is open and closed, and it covers the whole target component. The short-geodesic homotopy to $f$ makes the induced map on fundamental groups surjective (up to base-point change). A connected covering with surjective fundamental-group map has one sheet. Consequently $g$ is bijective; its local inverses are analytic by the analytic inverse function theorem and form its global analytic inverse. This argument does not assert that a weak compact-open approximation is a diffeomorphism.

Finally, if $M,N$ have a specified order $k'<\omega$, take analytic models $a:M\to A$ and $b:N\to B$ **of order $k'$**. For a given $C^k$ diffeomorphism $f$, approximate $bfa^{-1}$ as above by an analytic diffeomorphism $g$. The map back on the original manifolds is

$$
b^{-1}\circ g\circ a:M\longrightarrow N,
$$

and both it and its inverse are $C^{k'}$. For $k'=\omega$ simply use the prescribed analytic structures. For a concrete distinction, take a nonidentity smooth diffeomorphism of the line equal to the identity outside a bounded interval, for example the identity plus a nonzero smooth bump with derivative of absolute value less than one. It is not real analytic. Its pullback of the usual analytic atlas is therefore a *different* maximal analytic atlas, although the two induce the same smooth structure and are analytically isomorphic via the transporting map.

In dimensions two and three there is an additional, separate input: a topological manifold admits a smooth structure, unique up to diffeomorphism. Composing that result with the statement above gives existence and uniqueness up to real-analytic diffeomorphism starting from the **topological** manifold. It does not turn a specified homeomorphism into an analytic function in unchanged charts. Nor does it classify complex structures on a real surface.

## Proof depends on

- [Inverse function theorem](../../Analysis/calculus-in-normed-spaces/inverse-function-theorem.md)

## Sources

- Frédéric Paulin, [*Géométrie différentielle élémentaire*, ENS 2006–07, Théorèmes 2.12–2.13, pp. 21–22](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/coursENS_geodiff.pdf#page=21). Théorème 2.12, p. 21, is the statement above; Paulin refers to M. Hirsch, *Differential topology*, Chap. 2, for it and does not prove it. Théorème 2.13, p. 22, states the version for topological manifolds of dimension 2 or 3 reached in the last paragraph of the expansion.

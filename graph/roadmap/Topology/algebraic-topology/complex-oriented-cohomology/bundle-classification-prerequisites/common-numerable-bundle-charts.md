# Common numerable trivializations of two complex bundles

Let $E$ and $F$ be complex vector bundles of positive integer ranks over a compactly
generated space $B$. Let $\mathcal U$ and $\mathcal V$ be numerable trivializing covers for
$E$ and $F$, respectively. Thus each cover is point finite, with continuous weights in
$[0,1]$ summing to one and positive exactly on the corresponding open sets. Write the
weights as $\phi_U$ and $\psi_V$.

The distinct nonempty intersections $W=U\cap V$ form a numerable cover trivializing both
bundles. A weight for each such $W$ is

$$
\theta_W(b)=\sum_{\substack{U\in\mathcal U,\ V\in\mathcal V\\U\cap V=W}}
\phi_U(b)\psi_V(b).
$$

Each of these sums is finite. No neighbourhood condition stronger than point finiteness is
required.

## Depends on

- [Complex vector bundles of fixed rank](complex-vector-bundles.md)
- [Numerable covers by positive loci](numerable-covers-by-positive-loci.md)
- [Numerable trivializations of a fibre bundle](numerable-trivializations-of-a-fibre-bundle.md)

## Proof depends on

- Restriction of a [homeomorphism](../../../topological-spaces/homeomorphism.md) to a subspace and its image.
- Continuity of finite sums and products of real-valued functions.

## Sources

The common cover and its weights are derived here using the linked definition of numerability.

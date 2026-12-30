# Relative CW approximation of an n-connected map by cells of dimension above n

Let $n\ge0$ be an integer, let $A$ be a CW complex, $X$ a topological space and
$f\colon A\to X$ a continuous map such that

1. $f$ maps the set of path components of $A$ onto the set of path components of $X$, and one-to-one onto it if $n\ge1$;
2. for every $a\in A$ the induced homomorphism

    $$
    f_*\colon\pi_i(A,a)\longrightarrow\pi_i(X,f(a))
    $$

    is surjective for $1\le i\le n$ and injective for $1\le i<n$.

By 1, $X$ is empty if $A$ is.

Then there is a CW complex $Z$ with $A$ as a subcomplex such that every cell of
$Z$ outside $A$ has dimension at least $n+1$, and a weak homotopy equivalence
$g\colon Z\to X$ with $g|_A=f$.

## Depends on

- [CW complexes](../cw-complex.md)
- [CW subcomplex and CW pair](../cw-subcomplex.md)
- [Homomorphism induced on homotopy groups](../higher-homotopy-groups/homotopy-group-induced-homomorphism.md)
- [Weak homotopy equivalence](../higher-homotopy-groups/weak-homotopy-equivalence.md)

## Proof depends on

- [Homotopy groups via based maps of spheres](../higher-homotopy-groups/homotopy-group-based-sphere-maps.md)
- [Extension of a nullhomotopic sphere map over the disk](../higher-homotopy-groups/homotopy-group-zero-iff-extends-disk.md)
- [Cellular approximation theorem](../cellular-approximation-theorem.md)
- [Connectivity of a CW pair with only high-dimensional relative cells](../higher-homotopy-groups/cw-pair-high-cells-connected.md)
- [Long exact sequence of homotopy groups of a pair](../higher-homotopy-groups/homotopy-les-pair.md)

The proof also uses the change of basepoint along a path, which main states in Lean without a page as `HomotopyGroup.changeBasepointMulEquiv` (module `MathlibExt.Topology.Homotopy.BasepointChange`), together with its compatibility with the maps induced by $g$, to pass from the chosen $0$-cells to all basepoints.

## Related results

- [Relative CW approximation](relative-cw-approximation.md) treats an arbitrary map $f$, without a bound for the dimension of the cells.

## Expansion

A good expansion adds a page for the step from $k$ to $k+1$: attaching
$(k+1)$-cells that make a map injective on $\pi_k$ and surjective on $\pi_{k+1}$
and do not change $\pi_i$ for $i<k$. It also adds pages for the change of basepoint
in absolute homotopy groups, which main states in Lean as `HomotopyGroup.changeBasepointMulEquiv`, with its
compatibility with induced maps, and for compact subsets of CW complexes, which lie in
finite subcomplexes, as main states in Lean as `Topology.RelCWComplex.exists_finite_subcomplex_superset`.

## Sources

- [Allen Hatcher, *Algebraic Topology*, Cambridge University Press, 2002 (author's PDF dated 26 October 2022; §4.1, pp. 352–353, the construction of CW models by attaching cells)][hatcher2022online].

The statement for a map in this form and its proof are derived here.

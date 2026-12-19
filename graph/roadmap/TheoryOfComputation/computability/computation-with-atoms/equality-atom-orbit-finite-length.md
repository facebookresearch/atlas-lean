# Finite length over equality atoms

Take the equality atoms $(\mathbb N,=)$ and any field $K$ with trivial atom
action. Let $Q$ be a nonempty equivariant orbit-finite set over these atoms,
with $n$ orbits under all permutations of the atoms. Let $k$ be the least
nonnegative integer such that each element has a support of at most $k$ atoms.
A support is a finite set of atoms whose pointwise stabilizer fixes the element.

In the free vector space $\operatorname{Lin}_K(Q)$ with basis $e_q$ for
$q\in Q$, permutations act by $e_q\mapsto e_{\pi q}$ and linear extension.
Every strictly increasing chain of invariant subspaces has at most
$n\,k!\,(k+1)!$ strict inclusions. If $Q$ is empty, the free space has length
zero. In particular, the equality atoms have the finite length property:
linearizing the full set of tuples of any fixed finite arity gives finite
length under the coordinatewise action.

The bound concerns invariant subspaces, not ordinary dimension. The free
space on the equality atoms themselves is infinite-dimensional, even though
it has finite length. The extra factor $k!$ comes from the
[order types of distinct tuples](order-types-of-distinct-atom-tuples.md): after
choosing an order on the atoms isomorphic to $(\mathbb Q,<)$, the distinct
$k$-tuples split into $k!$ ordered orbits.

## Depends on

- [Orbit-finitely spanned vector spaces](orbit-finitely-spanned-vector-spaces.md)
- [Atom dimension of an equivariant orbit-finite set](atom-dimension.md)

## Proof depends on

- [Finite length over ordered atoms](ordered-atom-orbit-finite-length.md)
- [Order types of tuples of distinct rational atoms](order-types-of-distinct-atom-tuples.md)
- [Tuple covers of single atom orbits](tuple-covers-of-single-atom-orbits.md)
- [Length of a linearized disjoint union](linearized-disjoint-union-length.md)
- [Equivariant surjections do not increase linearized length](linearized-surjection-length.md)

## Sources

- M. Bojańczyk, J. Fijalkow, B. Klin and J. Moerman, [Orbit-Finite-Dimensional Vector Spaces and Weighted Register Automata](https://doi.org/10.46298/theoretics.24.13), *TheoretiCS* 3, article 13 (2024), §2, §4 (the distinction between dimension and invariant length, Definition 4.1, and Example 4.2), and Corollary 4.9 (including the order-type splitting in its proof).

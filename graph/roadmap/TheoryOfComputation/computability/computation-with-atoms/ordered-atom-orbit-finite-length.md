# Finite length over ordered atoms

Take the ordered atoms $(\mathbb Q,<)$ and any field $K$ with trivial atom
action. Let $Q$ be a nonempty equivariant orbit-finite set over these atoms,
with $n$ orbits under all order automorphisms. Let $k$ be the least nonnegative
integer such that each element has a support of at most $k$ atoms. A support
of an element is a finite set of atoms whose pointwise stabilizer fixes that
element.

In the free vector space $\operatorname{Lin}_K(Q)$ with basis $e_q$ for
$q\in Q$, order automorphisms act by $e_q\mapsto e_{\pi q}$ and linear
extension. Every strictly increasing chain of invariant subspaces has at
most $n(k+1)!$ strict inclusions. If $Q$ is empty, the free space has length
zero. In particular, the ordered atoms have the finite length property:
linearizing the full set of tuples of any fixed finite arity gives finite
length under the coordinatewise action.

The bound concerns invariant subspaces, not ordinary dimension. For example,
the free space on the ordered atoms themselves has the rationals as its
basis and is infinite-dimensional, even though it has finite length.

For the corresponding result over equality atoms, see
[Finite length over equality atoms](equality-atom-orbit-finite-length.md).

## Depends on

- [Orbit-finitely spanned vector spaces](orbit-finitely-spanned-vector-spaces.md)
- [Atom dimension of an equivariant orbit-finite set](atom-dimension.md)

## Proof depends on

- [Length recurrence for ordered-atom tuple spaces](ordered-atom-tuple-length.md)
- [Tuple covers of single atom orbits](tuple-covers-of-single-atom-orbits.md)
- [Length of a linearized disjoint union](linearized-disjoint-union-length.md)
- [Equivariant surjections do not increase linearized length](linearized-surjection-length.md)

## Sources

- M. Bojańczyk, J. Fijalkow, B. Klin and J. Moerman, [Orbit-Finite-Dimensional Vector Spaces and Weighted Register Automata](https://doi.org/10.46298/theoretics.24.13), *TheoretiCS* 3, article 13 (2024), §2 (Example 2.1), §3 (the definition of the free space), and §4 (the distinction between dimension and invariant length, Definition 4.1, and Theorem 4.8, including Eq. (6)).

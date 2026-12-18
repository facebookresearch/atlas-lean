# Tannaka duality for finite groups

Mathlib's isomorphism `TannakaDuality.FiniteGroup.equiv`: for an integral domain $k$ and a finite group $G$, the group $G$ is isomorphic to the group of monoidal natural automorphisms of the forgetful functor from the monoidal category of representations of $G$ on finitely generated $k$-modules. An element $g$ corresponds to the automorphism acting on every representation by $g$.

## Idea

The theorem recovers a finite group from its category of representations together with the forgetful functor and the tensor product. Injectivity comes from the regular representation on functions $G\to k$, where distinct elements act differently. For surjectivity, an automorphism compatible with tensor products acts on that function algebra by an algebra map, which must be evaluation at some $g$; naturality then forces it to be the action of $g$ everywhere.

## Statements

- [A finite group is the automorphism group of its forgetful functor](group-isomorphism-to-automorphisms-of-the-fibre-functor.md): the main statement, `TannakaDuality.FiniteGroup.equiv`.
- [The map to automorphisms of the forgetful functor is injective](the-map-to-automorphisms-is-injective.md)
- [Every automorphism of the forgetful functor comes from the group](the-map-to-automorphisms-is-surjective.md)

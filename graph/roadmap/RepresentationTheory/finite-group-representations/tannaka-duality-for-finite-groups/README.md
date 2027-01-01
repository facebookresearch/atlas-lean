# Tannaka duality for finite groups

Mathlib's isomorphism `TannakaDuality.FiniteGroup.equiv`: for an integral domain $k$ and a finite group $G$, the group $G$ is isomorphic to the group of monoidal natural automorphisms of the forgetful functor from the monoidal category of representations of $G$ on finitely generated $k$-modules. An element $g$ corresponds to the automorphism acting on every representation by $g$.

## Idea

The theorem recovers a finite group from its category of representations together with the forgetful functor and the tensor product. Injectivity comes from the regular representation on functions $G\to k$, where distinct elements act differently. For surjectivity, look at the component of an automorphism on that regular representation. Because the automorphism respects tensor products, this component is an algebra automorphism of the function algebra $k^G$. Composing it with evaluation at the identity gives an algebra map $k^G\to k$, which over an integral domain is evaluation at some element $g$. Naturality with respect to left translations then shows that the component on $k^G$ is right translation by $g$, and naturality with respect to the maps from $k^G$ into any representation shows that the automorphism acts by $g$ everywhere.

## Statements

- [Over an integral domain, a finite group is the group of monoidal automorphisms of its forgetful functor](group-isomorphism-to-automorphisms-of-the-fibre-functor.md): the main statement, `TannakaDuality.FiniteGroup.equiv`.
- [The map to automorphisms of the forgetful functor is injective](the-map-to-automorphisms-is-injective.md): serves the main statement: one half of the bijectivity from which the isomorphism is built.
- [Over an integral domain, every monoidal automorphism of the forgetful functor comes from the group](the-map-to-automorphisms-is-surjective.md): serves the main statement: the other half of that bijectivity.

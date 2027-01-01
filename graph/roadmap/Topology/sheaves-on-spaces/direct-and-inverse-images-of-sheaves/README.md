# Direct and inverse images of sheaves

Let $f:X\to Y$ be a continuous map and $\mathcal C$ a category. The direct image functor sends a $\mathcal C$-valued sheaf $F$ on $X$ to the sheaf $f_{\ast}F$ on $Y$ with $f_{\ast}F(V)=F(f^{-1}(V))$ for open $V\subseteq Y$, and acts on morphisms of sheaves by the same formula.

## Idea

Preimages of open covers are open covers, so pushing sections forward keeps the sheaf condition. The inverse image goes the other way and is characterised by being left adjoint to the direct image.

For a sheaf of sets $G$ on $Y$ the inverse image is built in two steps. The inverse-image presheaf assigns to an open $U\subseteq X$ the colimit of $G(V)$ over the open sets $V$ of $Y$ that contain $f(U)$, along restriction to smaller $V$. This presheaf need not be a sheaf. For a two-point discrete space mapping to a point, take $G$ with at least two sections over the point: the inverse-image presheaf assigns the same set to every nonempty open, with identity restrictions, so two different values on the two singletons cannot glue. Its sheafification is the inverse image $f^{-1}G$, whose stalk at $x$ is canonically $G_{f(x)}$.

## Statements

- [The direct image functor on sheaves (`TopCat.Sheaf.pushforward`)](the-direct-image-functor-on-sheaves.md)
- [Inverse image is left adjoint to direct image (`TopCat.Sheaf.pullbackPushforwardAdjunction`)](inverse-image-is-left-adjoint-to-direct-image.md): Serves the main statement: it introduces the inverse image as the left adjoint of the direct image.
- [Global sections of an acyclic sheaf resolution](sections-of-an-acyclic-sheaf-resolution.md): computes cohomology when the direct image complex is a resolution.
- [Global sections of a complex with acyclic terms and cohomology sheaves](sections-of-a-complex-with-acyclic-cohomology-sheaves.md): computes sections of the higher direct images in the second case.
- [Cohomology of a sheaf from its direct images in two degenerate cases](cohomology-from-direct-images-in-two-degenerate-cases.md)

## In Mathlib

- [The inverse image of a presheaf, as a left Kan extension along the preimage functor on open sets](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Sheaves/Presheaf.lean#L282 "TopCat.Presheaf.pullback")
- [The inverse image of a sheaf is the sheafification of its inverse image as a presheaf](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Sheaves/Functors.lean#L95 "TopCat.Sheaf.pullbackIso")
- [The stalk of the inverse image of a presheaf at $x$ is the stalk of the presheaf at $f(x)$](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Sheaves/Stalks.lean#L323 "TopCat.Presheaf.stalkPullbackIso")

## Sources

- The Stacks Project, Section 6.21, <https://stacks.math.columbia.edu/tag/008C>: Lemmas 6.21.3, 6.21.5 and 6.21.8, for sheaves of sets.

# Direct and inverse images of sheaves

Let $f:X\to Y$ be a continuous map and $\mathcal C$ a category. The direct image functor sends a $\mathcal C$-valued sheaf $F$ on $X$ to the sheaf $f_{\ast}F$ on $Y$ with $f_{\ast}F(V)=F(f^{-1}(V))$ for open $V\subseteq Y$, and acts on morphisms of sheaves by the same formula.

## Idea

Preimages of open covers are open covers, so pushing sections forward keeps the sheaf condition. The inverse image goes the other way and is characterised by being left adjoint to the direct image.

## Statements

- [The direct image functor on sheaves (`TopCat.Sheaf.pushforward`)](the-direct-image-functor-on-sheaves.md)
- [Inverse image is left adjoint to direct image (`TopCat.Sheaf.pullbackPushforwardAdjunction`)](inverse-image-is-left-adjoint-to-direct-image.md): Serves the main statement: it introduces the inverse image as the left adjoint of the direct image.
- [Cohomology of a sheaf from its direct images in two degenerate cases](cohomology-from-direct-images-in-two-degenerate-cases.md)

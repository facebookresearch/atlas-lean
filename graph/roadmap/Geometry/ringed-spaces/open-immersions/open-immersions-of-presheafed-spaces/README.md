# Open immersions of presheafed spaces

Let $C$ be any category. A morphism $f:(X,F)\to(Y,G)$ of $C$-valued presheafed spaces is an open immersion precisely when its continuous map is a homeomorphism onto an open subspace of $Y$ and, for every open $U\subseteq X$, the section map $G(f(U))\to F(f^{-1}(f(U)))$ is an isomorphism in $C$. Here $f^{-1}(f(U))=U$ because the map on points is injective.

## Idea

The underlying map places one space inside another. Comparing sections on each open part of the image tests whether it identifies the presheaves there as well.

## Statements

- [An open immersion of presheafed spaces](open-immersion.md)
- [An open immersion identifies its source with a restriction](isomorphism-with-the-restriction.md)
- [An open immersion induces isomorphisms on stalks](isomorphisms-on-stalks.md)
- [Recognising an open immersion of sheafed spaces from its stalks](stalk-criterion.md) gives a converse for sheafed spaces when the underlying map is an open embedding and the category of values satisfies the hypotheses on that page.

## Background

- [Stalks](../../stalks/README.md)

## In Mathlib

Source: Mathlib, [`AlgebraicGeometry.SheafedSpace.IsOpenImmersion`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/RingedSpace/OpenImmersion.lean#L80 "AlgebraicGeometry.SheafedSpace.IsOpenImmersion") (the sheafed-space predicate).

Source: Mathlib, [`AlgebraicGeometry.LocallyRingedSpace.IsOpenImmersion`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/RingedSpace/OpenImmersion.lean#L89 "AlgebraicGeometry.LocallyRingedSpace.IsOpenImmersion") (the locally ringed-space predicate).

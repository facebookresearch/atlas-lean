# Continuity at a point and on a set

If $f:X\to Y$ is continuous between topological spaces and $A\subseteq X$, then $f(\overline A)\subseteq\overline{f(A)}$. Neither space needs to be Hausdorff.

## Idea

To test whether $f(x)$ lies in the closure of the image, start with a neighbourhood of $f(x)$ and pull it back. If $x$ lies in the closure of $A$, that preimage cannot miss $A$.

## Statements

- [A continuous map sends the closure of a set into the closure of its image (`image_closure_subset_closure_image`)](continuous-image-of-closure.md)
- [A map between topological spaces is continuous if and only if preimages of closed sets are closed](continuous-iff-closed-preimages.md) — Gives the closed-preimage criterion that lets one pull back a closed set containing the image.
- [The composite of two continuous maps is continuous](continuous-maps-composite-continuous.md) — Shows that the class of maps preserving this closure inclusion is stable under composition.
- [Constant maps between topological spaces are continuous](constant-map-continuous.md) — Supplies examples where the image of any nonempty set consists of a single point.
- [Points of continuity of a Baire-one map](baire-one-continuity-points.md) — Locates a dense set of points where the local continuity test holds for a Baire-one map under additional hypotheses.
- [Is Baire One](is-baire-one.md) — Defines the pointwise limits of continuous maps to which the continuity-point theorem applies.

## In Mathlib

- [Continuity on a subset as continuity of the restricted map](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/ContinuousOn.lean#L110 "continuousOn_iff_continuous_domRestrict")

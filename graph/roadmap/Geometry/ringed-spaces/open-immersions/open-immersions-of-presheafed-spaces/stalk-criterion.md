# Recognising an open immersion of sheafed spaces from its stalks

Let $C$ be a concrete category with all small limits and colimits. Assume its forgetful functor to sets preserves small limits and filtered colimits and reflects isomorphisms (a morphism inducing a bijection is already an isomorphism). Let $f:(X,F)\to(Y,G)$ be a morphism of $C$-valued sheafed spaces whose continuous map is a homeomorphism onto an open subspace. If $G_{f(x)}\to F_x$ is an isomorphism for every $x\in X$, then $f$ is an open immersion: its section map on the image of every open of $X$ is an isomorphism.

Source: Mathlib, [`AlgebraicGeometry.SheafedSpace.IsOpenImmersion.of_stalk_iso`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/RingedSpace/OpenImmersion.lean#L754 "AlgebraicGeometry.SheafedSpace.IsOpenImmersion.of_stalk_iso").

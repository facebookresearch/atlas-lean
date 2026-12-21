# Tensoring a surjection onto a flat module preserves its kernel

Let $R$ be a commutative ring with identity, and let $f:N\to P$ be a surjective $R$-linear map with $P$ flat over $R$. For every $R$-module $A$ there is an $R$-linear isomorphism

$$\ker\!\left(\operatorname{id}_A\otimes f:A\otimes_R N\to A\otimes_R P\right)\ \longrightarrow\ A\otimes_R\ker f.$$

Its inverse is induced by the inclusion $\ker f\hookrightarrow N$: it sends $a\otimes x$ to the corresponding tensor in $A\otimes_R N$. Here the target $P$ of the original surjection is flat. Neither the tensor factor $A$ nor the source $N$ is required to be flat.

## Related results

- [Right exactness of tensoring: equality of image and kernel](right-exactness.md) identifies the image at the middle term; here the map from the tensored kernel is also injective.
- [Kernels of surjections between flat modules](../../../../../RingTheory/modules/flatness-and-faithfully-flat-descent/flat-modules-and-exact-tensor-products/kernel-of-surjective.md) concerns flatness of the kernel itself when both modules are flat.
- [Tensoring with a flat module preserves the kernel of a linear map](kernel-with-a-flat-tensor-factor.md)

## Sources

- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Proposition (9.16)(1), p. 56, for exactness after tensoring a short exact sequence whose quotient is flat. The pinned theorem gives the displayed kernel identification in this direction.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [LinearMap.kerLTensorEquivOfSurjective](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Flat/Equalizer.lean#L233 "LinearMap.kerLTensorEquivOfSurjective").

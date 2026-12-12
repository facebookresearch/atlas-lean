# The differentials of a plane curve are free on `dx` where `∂f/∂y` is a unit

Let `A` be a
commutative ring, `f ∈ A[x, y]` and `B = A[x, y] / (f)`, with `x = X 0` and `y = X 1`. For a
`B`-algebra `C` in which the image of `∂f/∂y` (`MvPolynomial.pderiv 1 f`) is a unit, the
`C`-module `C ⊗_B Ω[B⁄A]` has a basis consisting of `1 ⊗ dx̄`. With `C` a localization of `B` at
an element or a prime where `∂f/∂y` is invertible, `Ω[B⁄A]` is free on `dx̄` there.

This is the "in particular" of item 2 of the Jacobian criterion for a plane curve over a ring;
the presentation of `Ω[B⁄A]` is `MvPolynomial.kaehlerDifferential_planeCurve`.

## Sources

- The Stacks Project, Lemma 10.131.9 (Tag 00RU), the conormal exact sequence for a quotient, which gives the presentation of `Ω[B⁄A]`.

# Angles between vectors

In a real inner product space, the unoriented angle of two vectors is the principal arccosine of their inner product divided by the product of their norms. The quotient is taken to be zero if either vector vanishes, giving an angle of $\pi/2$.

## Idea

Read the numerator together with the denominator: it is the inner product *relative to the two lengths*, not the inner product alone, that selects an angle from $0$ to $\pi$.

Source: [Mathlib, `InnerProductGeometry.angle`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Angle/Unoriented/Basic.lean#L41 "InnerProductGeometry.angle").

## Statements

- [The angle from the normalised inner product](the-angle-from-the-normalised-inner-product.md)
- [Symmetry of the vector angle](symmetry-of-the-vector-angle.md)
- [Which vectors make a zero angle?](which-vectors-make-a-zero-angle.md)
- [Which vectors make a straight angle?](which-vectors-make-a-straight-angle.md)
- [Orthogonality and a right angle](orthogonality-and-a-right-angle.md)

## In Mathlib

- [Lower bound for the vector angle](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Angle/Unoriented/Basic.lean#L82 "InnerProductGeometry.angle_nonneg")
- [Upper bound for the vector angle](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Angle/Unoriented/Basic.lean#L86 "InnerProductGeometry.angle_le_pi")

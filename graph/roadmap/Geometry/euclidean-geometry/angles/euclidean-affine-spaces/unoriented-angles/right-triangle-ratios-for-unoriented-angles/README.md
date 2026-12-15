# Right-triangle ratios for unoriented angles

Work in an affine space modelled on a real inner product space, with the distance between two points given by the norm of their displacement vector. Suppose $A,B,C$ form a right angle at $B$. The cosine of the angle at $C$ is the distance from $C$ to $B$ divided by the distance from $A$ to $C$. An angle with an endpoint at its vertex is $\pi/2$, and division by zero returns zero.

## Idea

For the cosine at $C$, the numerator is the length of the leg touching $C$. The denominator is the length of the side opposite the right angle at $B$.

Source: [Mathlib, `EuclideanGeometry.cos_angle_of_angle_eq_pi_div_two`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Angle/Unoriented/RightAngle.lean#L397 "EuclideanGeometry.cos_angle_of_angle_eq_pi_div_two").

## Statements

- [Cosine as the adjacent side divided by the hypotenuse](cosine-as-the-adjacent-side-divided-by-the-hypotenuse.md)
- [Sine as the opposite side divided by the hypotenuse](sine-as-the-opposite-side-divided-by-the-hypotenuse.md)
- [Tangent as the ratio of the two legs](tangent-as-the-ratio-of-the-two-legs.md)

## Background

- [Angles at a point](../angles-at-a-point/README.md)
- [The Pythagorean criterion](../the-pythagorean-criterion/README.md)

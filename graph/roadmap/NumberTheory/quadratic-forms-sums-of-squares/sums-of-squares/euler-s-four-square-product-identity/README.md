# Euler’s four-square product identity

Let $a,b,c,d,x,y,z,w$ belong to any commutative ring. Then

$$\begin{aligned}(a^2+b^2+c^2+d^2)(x^2+y^2+z^2+w^2)={}&(ax-by-cz-dw)^2\\&+(ay+bx+cw-dz)^2\\&+(az-bw+cx+dy)^2\\&+(aw+bz-cy+dx)^2.\end{aligned}$$

## Idea

The four expressions on the right are bilinear: each uses one entry from each quadruple. The signs pair off the cross terms when the squares are added.

## Statements

- [A polynomial formula for multiplying two sums of four squares](a-polynomial-formula-for-multiplying-two-sums-of.md) — `euler_four_squares`.

## In Mathlib

- [`Nat.sum_four_squares`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/SumFourSquares.lean#L202 "Nat.sum_four_squares") — lagrange’s representation theorem for natural numbers.

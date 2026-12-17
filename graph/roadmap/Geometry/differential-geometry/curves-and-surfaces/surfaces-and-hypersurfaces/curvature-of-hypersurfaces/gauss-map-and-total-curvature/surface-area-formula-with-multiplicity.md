# The surface area formula with multiplicity

Let $M$ and $\Sigma$ be smooth embedded surfaces without boundary in $\mathbb R^3$, with induced area measures $dA_M$ and $dA_\Sigma$. Let $f:M\to\Sigma$ be smooth and $E\subseteq M$ be Borel. Compute $J_f$ by viewing $f$ as a map into $\mathbb R^3$. Then

$$
\int_E J_f(x)\,dA_M(x)=\int_\Sigma \#\bigl(E\cap f^{-1}(\{y\})\bigr)\,dA_\Sigma(y).
$$

The count is zero for an empty fibre and $+\infty$ for an infinite fibre. The counting function is measurable for the completed area measure, and both integrals are interpreted as nonnegative integrals that may equal $+\infty$.

## Depends on

- [The tangential Jacobian of a surface map](tangential-surface-jacobian.md)
- [Riemannian volume](../../../../differentiable-manifolds/riemannian-geometry/riemannian-volume/riemannian-volume.md)

## Proof depends on

- [Unsigned area on one patch and across charts](../../smooth-embedded-surface-patches/unsigned-area.md)

## Sources

- Leon Simon, Lectures on Geometric Measure Theory, Proceedings of the Centre for Mathematical Analysis, Australian National University, vol. 3 (1983; first published 1984), ISBN 0-86784-429-9, §8, equations (8.2)–(8.4), printed pp. 46–47, and Example (2), printed p. 48. https://maths.anu.edu.au/files/CMAProcVol3-Complete_1.pdf#page=59

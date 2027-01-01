# First infinite gradient in a simple compression wave

Use the characteristic representation of a plane simple wave with vanishing minus invariant $J_-$ in an inviscid, nonconducting perfect gas without body forces. Let $\gamma>1$ be the constant heat-capacity ratio and $c_0>0$ the reference sound speed. Prescribe the initial velocity $U\in C^1(\mathbb R)$ with $c_0+(\gamma-1)U(a)/2>0$ at every label $a$; this is the initial sound speed. Assume $U'$ attains a negative minimum $m$.

For $t\ge 0$ label the straight rays by their initial position $a\in\mathbb R$. The ray has position $X(a,t)=a+[c_0+(\gamma+1)U(a)/2]t$ and carries velocity $U(a)$. The first time when $X_a$ vanishes anywhere is

$$
t_*=-\frac{2}{(\gamma+1)m}.
$$

For each fixed $0\le t<t_*$, reconstruct the velocity $u(\cdot,t):\mathbb R\to\mathbb R$ by $u(X(a,t),t)=U(a)$ for every $a\in\mathbb R$. Its spatial slope is

$$
u_x(X(a,t),t)=\frac{U'(a)}{1+\tfrac{\gamma+1}{2}tU'(a)}.
$$

At each label with $U'(a)=m$ this tends to $-\infty$ as $t$ increases to $t_*$.

## Depends on

- [Transport of a simple wave in a perfect gas](simple-wave.md)
- [Continuous differentiability on a set](../../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Fréchet derivative at a point](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Partial derivative along a coordinate axis](../../../../Analysis/real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)

## Proof depends on

- [Intermediate value theorem](../../../../Analysis/real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md)

- [Mean value theorem for real functions](../../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md)
- [Inverse function theorem](../../../../Analysis/calculus-in-normed-spaces/inverse-function-theorem.md)
- [Chain rule for Jacobian matrices](../../../../Analysis/real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md)

## Sources

- D. Tong, [*Fluid Mechanics*](https://www.damtp.cam.ac.uk/user/tong/fluids/fluids.pdf), Cambridge lecture notes, PDF dated 10 June 2026, §4.5.3, (4.87)–(4.91), pp. 164–166, and §4.5.4, the slope calculation after (4.96), pp. 168–169. The minimum is assumed attained as in the minimisation following (4.91); the slope is in the original velocity and position variables.
- H. Lamb, [*Hydrodynamics*](https://archive.org/details/hydrodynamics00lamb), 6th ed. (1932), Dover printing (1945), Art. 282, p. 483, first paragraph (vertical tangent); Art. 283, (8)–(9), pp. 483–484 (profile law). The time formula is Tong’s.

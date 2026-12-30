# Transport of a simple wave in a perfect gas

Let the velocity $u$ and density $\rho>0$ solve the isentropic Euler equations in one dimension on an open set of positions $x$ and times $t$. Assume $C^1$ fields, no body forces, no viscosity and no heat transfer. The gas is perfect with pressure $p=K\rho^\gamma$, where $K>0$ and the heat-capacity ratio $\gamma>1$ are constant. Write $c=\sqrt{\gamma p/\rho}$ for sound speed and $c_0$ for its value when $\rho=\rho_0$, with $\rho_0>0$ fixed.

Consider a simple wave of the plus family: the opposite Riemann invariant takes one value across the region, here normalised by

$$
J_-=u-\frac{2(c-c_0)}{\gamma-1}=0.
$$

Let $x(t)$ be a characteristic with $dx/dt=u+c$ through $(a,0)$, where $a$ is its initial position. Set $U(a)=u(a,0)$. On the connected time interval containing zero for which this characteristic stays in the region, its position and the values it carries satisfy

$$
x(t)=a+\left(c_0+\frac{\gamma+1}{2}U(a)\right)t,\qquad
u(x(t),t)=U(a),\qquad \rho(x(t),t)=\rho(a,0).
$$

Thus the propagation speed $u+c$ is fixed along each ray but may vary between rays.

## Depends on

- [Real square root](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)
- [Real power of a real number](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md)
- [Ideal-gas sound speed](../speed-of-sound-in-an-ideal-gas.md)
- [Continuous differentiability on a set](../../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Fréchet derivative at a point](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [Riemann invariants for isentropic gas flow](riemann-invariants.md)

- [Derivative of an interval integral at the upper endpoint](../../../../Analysis/real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md)
- [Zero derivative within a closed interval gives a constant function](../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/eq-of-has-deriv-within-at-zero.md)

## Sources

- H. Lamb, [*Hydrodynamics*](https://archive.org/details/hydrodynamics00lamb), 6th ed. (1932), Dover printing (1945), Art. 282, (7) and closing discussion, pp. 482–483; Art. 283, (5), (8)–(9), pp. 483–484. The spatial coordinate here is Lamb’s $y$, not his particle label.
- D. Tong, [*Fluid Mechanics*](https://www.damtp.cam.ac.uk/user/tong/fluids/fluids.pdf), Cambridge lecture notes, PDF dated 10 June 2026, §§4.5.2–4.5.3, region V on p. 163 and (4.86)–(4.90), pp. 164–165. The initial position $a$ replaces $\xi_+$.

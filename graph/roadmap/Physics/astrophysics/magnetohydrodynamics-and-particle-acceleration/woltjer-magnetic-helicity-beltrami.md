# Woltjer's magnetic helicity conservation and Beltrami minimum

In a perfectly conducting fluid enclosed by a perfectly conducting wall, the magnetic helicity is an invariant of the motion. Among all fields with prescribed helicity, the magnetic energy is stationary exactly at linear force-free (Beltrami) fields, and the minimum is the Beltrami field whose constant is the curl eigenvalue of smallest modulus.

Setting: a bounded, simply connected domain $V \subset \mathbb{R}^3$ with smooth connected boundary and unit normal $n$; smooth velocity $u$ with $u\cdot n = 0$ on $\partial V$; magnetic field $B$ obeying the ideal induction equation $\partial_t B = \nabla\times(u\times B)$, $\nabla\cdot B = 0$, $B\cdot n = 0$ on $\partial V$; vector potential $A$ with $B = \nabla\times A$ and gauge $n\times A = 0$ on $\partial V$; helicity and energy

$$
H(B) = \int_V A\cdot B\,dV, \qquad W(B) = \frac{1}{2}\int_V |B|^2\,dV .
$$

**Theorem (Woltjer 1958).** The helicity $H$ is independent of the admissible gauge and is constant in time under ideal evolution. On the set of smooth divergence-free fields tangent to $\partial V$ with prescribed $H \neq 0$, a field is a critical point of $W$ if and only if

$$
\nabla\times B = \alpha B
$$

for a constant $\alpha$; then $W = \frac{1}{2}\alpha H$. Hence the minimum energy for given $H$ is $\frac{1}{2}|\lambda_1||H|$, attained by the Beltrami eigenfield whose eigenvalue $\lambda_1$ has the smallest modulus among curl eigenvalues of the same sign as $H$.

## Depends on

- [Alfvén's frozen-in magnetic flux theorem](alfven-frozen-in-magnetic-flux.md)

## Proof depends on

- [Alfvén's frozen-in magnetic flux theorem](alfven-frozen-in-magnetic-flux.md)

## Expansion

1. Prove gauge invariance of $H$ using $B\cdot n = 0$ and simple connectivity.
2. Using the induction equation in the form $\partial_t A = u\times B + \nabla\varphi$, compute $dH/dt$ and show that it reduces to a boundary flux that vanishes when $u\cdot n = B\cdot n = 0$.
3. Show that $\int_V|B|^2 = \int_V A\cdot\nabla\times B$ under the gauge $n\times A = 0$.
4. Apply the Lagrange multiplier rule to $W$ subject to fixed $H$, obtaining $\nabla\times B = \alpha B$ with constant $\alpha$, and deduce $W = \alpha H/2$.
5. Prove that the inverse curl (Biot–Savart operator) on divergence-free fields tangent to $\partial V$ is compact and self-adjoint, so curl has a discrete spectrum and the extremal eigenvalue is attained.

## Sources

- L. Woltjer, "A theorem on force-free magnetic fields", Proceedings of the National Academy of Sciences 44 (1958), 489–491, doi:10.1073/pnas.44.6.489. Helicity invariance and the constant-$\alpha$ minimum-energy state.
- H. K. Moffatt, Magnetic Field Generation in Electrically Conducting Fluids, Cambridge University Press, Cambridge, 1978, ISBN 0-521-21640-0. Chapter on magnetic helicity and its topological interpretation.

# Pfaffelmoser–Lions–Perthame global regularity for 3D Vlasov–Poisson

The three-dimensional Vlasov–Poisson system, which describes collisionless stellar systems and collisionless plasmas, has global smooth solutions for all smooth, compactly supported initial data. Pfaffelmoser proved this by controlling the growth of velocity support; Lions and Perthame independently proved global existence by propagating velocity moments.

Setting: For $f(t,\mathbf x,\mathbf v)\ge0$ on $[0,\infty)\times\mathbb R^3\times\mathbb R^3$ consider

$$
\partial_tf+\mathbf v\cdot\nabla_{\mathbf x}f+\mathbf E\cdot\nabla_{\mathbf v}f=0,\qquad \mathbf E(t,\mathbf x)=\gamma\int_{\mathbb R^3}\frac{\mathbf x-\mathbf y}{|\mathbf x-\mathbf y|^3}\rho(t,\mathbf y)\,d\mathbf y,\qquad \rho=\int f\,d\mathbf v,
$$

with $\gamma=+1$ for a plasma and $\gamma=-1$ for gravitation (in units with $G=1$ and unit particle mass), and initial datum $f(0)=f_0$.

**Theorem (Lions–Perthame 1991; Pfaffelmoser 1992).**

1. (Pfaffelmoser) For every $f_0\in C^1_c(\mathbb R^6)$ with $f_0\ge0$ and either sign of $\gamma$, there is a unique global classical solution $f\in C^1([0,\infty)\times\mathbb R^6)$, and $f(t)$ has compact support for every $t\ge0$.
2. (Lions–Perthame) If $f_0\in L^1\cap L^\infty(\mathbb R^6)$, $f_0\ge0$, and $\iint|\mathbf v|^{m_0}f_0\,d\mathbf x\,d\mathbf v< \infty$ for some $m_0>3$, there is a global weak solution whose velocity moments of order up to $m_0$ remain bounded on bounded time intervals.

## Depends on

- [Liouville theorem for Hamiltonian flows](../../classical-mechanics/hamiltonian-and-lagrangian-mechanics/liouville-theorem-for-hamiltonian-flows.md)

## Proof depends on

- [Liouville theorem for Hamiltonian flows](../../classical-mechanics/hamiltonian-and-lagrangian-mechanics/liouville-theorem-for-hamiltonian-flows.md)

## Expansion

1. Write the characteristic system and use Liouville's theorem to show that $f$ is transported by a measure-preserving flow, so all $L^p$ norms of $f$ are conserved.
2. Prove local existence and uniqueness of classical solutions and the continuation criterion: the solution extends as long as the velocity support stays bounded.
3. Prove conservation of energy and the resulting a priori bound on kinetic energy, with the sign of $\gamma$ handled by Hardy–Littlewood–Sobolev interpolation in the gravitational case.
4. Pfaffelmoser's argument: bound the velocity increment along characteristics over short time intervals by splitting the field integral into regions of good and bad relative velocity, giving a polynomial bound on the velocity support.
5. Lions–Perthame argument: derive an integral inequality for the moments $\iint|\mathbf v|^mf$ using the representation of $\mathbf E$ along characteristics, and close it for $m_0>3$.
6. For $m_0>6$ Lions and Perthame assert more: if $f_0$ also satisfies their smoothness, decay and shifted velocity-integrability hypotheses, the solution in item 2 is a global classical solution and is unique. Spell these hypotheses out and prove this case separately; propagation of moments alone is not enough for it.

## Sources

- K. Pfaffelmoser, "Global classical solutions of the Vlasov–Poisson system in three dimensions for general initial data," Journal of Differential Equations 95 (1992), 281–303. DOI: 10.1016/0022-0396(92)90033-J.
- P.-L. Lions and B. Perthame, "Propagation of moments and regularity for the 3-dimensional Vlasov–Poisson system," Inventiones Mathematicae 105 (1991), 415–430. DOI: 10.1007/BF01232273.
- J. Schaeffer, "Global existence of smooth solutions to the Vlasov–Poisson system in three dimensions," Communications in Partial Differential Equations 16 (1991), 1313–1335. Simplified version of Pfaffelmoser's argument.

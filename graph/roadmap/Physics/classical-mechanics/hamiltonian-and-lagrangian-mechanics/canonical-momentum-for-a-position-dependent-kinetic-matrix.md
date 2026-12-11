# Canonical momentum for a position-dependent kinetic matrix

Let $q$ range over an open subset of $\mathbb R^n$, $n\ge1$. Let $G(q)$ be a smooth real symmetric positive definite matrix, $A(q)$ a smooth covector field written in column coordinates, and $V(q)$ a smooth real potential. For the velocity $v$ at $q$, consider

$$L(q,v)=\tfrac12 v^{\mathsf T}G(q)v+A(q)^{\mathsf T}v-V(q).$$

The canonical momentum and the Hamiltonian in momentum coordinates are

$$p=G(q)v+A(q),\qquad H(q,p)=\tfrac12(p-A(q))^{\mathsf T}G(q)^{-1}(p-A(q))+V(q).$$

The inverse matrix acts on the difference $p-A(q)$, not on the canonical momentum alone. When $A=0$, this gives the usual inverse-matrix formula for purely quadratic kinetic energy.

## Depends on

- [Euclidean space $\mathbb{R}^n$](../../../Analysis/function-spaces/sobolev-embedding-theorem/e.md): both $q$ and the velocity coordinates are real $n$-tuples; $p$ and $A$ are the corresponding covector coordinates.
- [Legendre transform and hyperregular Lagrangians](variational-mechanics-and-noether-theory/legendre-transform-and-hyperregular-lagrangian.md): the canonical momentum is the derivative with respect to velocity at fixed position. The Hamiltonian is $p^{\mathsf T}v-L$ evaluated at the velocity with that momentum.

## Proof depends on

- [Coordinate Derivative](coordinate-derivative.md): differentiate at fixed $q$ in the velocity direction $e_j$. The two terms obtained from the quadratic form agree by symmetry of $G(q)$, giving $(G(q)v)_j$; the linear term adds $A_j(q)$.
- [A positive definite operator is invertible](../../../Probability/statistical-estimation/fisher-information-and-the-cram-r-rao-bound/likelihood-inference-with-a-vector-parameter/is-unit-of-inner-self-pos.md): positive definiteness makes the kinetic matrix invertible at each $q$. Insert $v=G(q)^{-1}(p-A(q))$ into the Legendre transform; the linear velocity term cancels against its contribution to $p^{\mathsf T}v$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=329), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §10.5.1, Example 10.5.1, (10.5.9), (10.5.11)–(10.5.12), pp. 318–319, and Example 10.5.2, (10.5.13), (10.5.17)–(10.5.18), pp. 319–320. These examples give the formulas; the velocity differentiation and substitution above verify them directly.

## Related topics

- [Lagrangian and Hamiltonian of a charged particle in an electromagnetic field](charged-particle-in-an-electromagnetic-field.md): for a Cartesian charged particle, the kinetic matrix is $mI$. That page also allows time-dependent electromagnetic potentials and treats the resulting motion; here the kinetic matrix may vary with position and need not be diagonal.

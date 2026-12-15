# Interaction-picture matrix elements on occupation kets

Free evolution contributes a phase at each end of a transition. Their difference, rather than either absolute energy, fixes the phase of the interaction-picture matrix element.

**Definition.** Use the [finite-mode scalar domain](../finite-mode-scalar-field.md) with orthonormal kets $|n\rangle$ and the [normal-ordered energy](../energy-of-field-quanta.md) $E(n)=\sum_{k\in K}\omega_k n_k$. Fix $t_0\in\mathbb R$. Let $W$ be a finite complex linear combination of finite words in the retained ladder operators, acting on the finite-particle domain $\mathcal D$, the finite linear span of the occupation kets. For $s\in\mathbb R$ define $F(s)|n\rangle=e^{-iE(n)(s-t_0)}|n\rangle$, extend linearly and set $W_I(s)=F(s)^{-1}WF(s)$. Thus, for $W_{rn}=\langle r|W|n\rangle$,

$$
(W_I(s))_{rn}=e^{i(E(r)-E(n))(s-t_0)} W_{rn}.
$$

The reference time shifts the origin of the free phase from $0$ to $t_0$. Neither $W$ nor $W_I$ includes a coupling constant. Symmetry of $W$ on the domain is appropriate for a physical Hamiltonian perturbation but is not needed to define these coefficients.

## Why the sums stop

The inverse of $F(s)$ is given by the opposite phase. Each word maps $|n\rangle$ to a multiple of at most one occupation ket, since each individual ladder does. Hence each column of $W$ has finite support, independent of $s$ after conjugation. A product of two such columns is summed over only finitely many intermediate occupations for any fixed input ket. No bound on the occupation numbers, or boundedness of $W$ on the Hilbert completion, is assumed.

## Depends on

- [A free real scalar field with a finite mode cutoff](../finite-mode-scalar-field.md)
- [Energy accounting for a free scalar field](../energy-of-field-quanta.md)

## Proof depends on

- [A free real scalar field with a finite mode cutoff](../finite-mode-scalar-field.md)
- [Energy accounting for a free scalar field](../energy-of-field-quanta.md)

## Sources

- David Tong, *Quantum Field Theory*, [§3.1, Eqs. (3.211)–(3.215)](https://www.damtp.cam.ac.uk/user/tong/qft/qfthtml/S3.html#SS1), for conjugation by the free evolution. The matrix-element formula evaluates that conjugation on the two named energy kets.
- David Tong, [§2.4, Eqs. (2.116)–(2.126)](https://www.damtp.cam.ac.uk/user/tong/qft/qfthtml/S2.html#SS4), for the free energies and occupation sectors.

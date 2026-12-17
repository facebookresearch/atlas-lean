# Shared branch state for fixed checked answers

Use the checked-answer measurements $M_{\omega,x}^{a_C}$ and $N_{\omega,y}^{b_C}$ for a fixed repeated strategy and coordinate $i$ outside the checked set $C$. Assume the strategy is in symmetric form: both local spaces are $\mathbb C^d$ for $d\ge 1$, and the shared unit vector is $\psi=\sum_{j=1}^d s_j e_j\otimes e_j$ in a common orthonormal basis, with $s_j\ge 0$ and $\sum_{j=1}^d s_j^2=1$. Any finite-dimensional strategy can be put in this form without changing its answer law: if necessary, pad the smaller space and extend its effects by zero on the added subspace except for one effect per POVM, which is extended by the identity there; then apply a Bob-side unitary taking Bob’s Schmidt basis to Alice’s and conjugate Bob’s effects by the same unitary. Let $\rho=\sum_{j=1}^d s_j^2 e_j e_j^*$ be the reduced density matrix on either side. Write $\mathbf A,\mathbf B$ for the random answer vectors. Fix values of $(\Omega_{-i},X_i,Y_i,\mathbf A|_C,\mathbf B|_C)$ equal to $(\omega,x,y,a_C,b_C)$ with positive joint probability.

For each local triple $(\omega,x,a_C)$ choose a unitary $U$ such that $U(M_{\omega,x}^{a_C})^{1/2}\rho^{1/2}$ is positive semidefinite. For each $(\omega,y,b_C)$ choose a unitary $V$ such that $V(N_{\omega,y}^{b_C})^{1/2}\rho^{1/2}$ is positive semidefinite. The square roots are the positive semidefinite ones. Put $S=U(M_{\omega,x}^{a_C})^{1/2}$ and $T=V(N_{\omega,y}^{b_C})^{1/2}$. The shared branch state is the unit vector

$$
\Psi_{\omega,x,y,a_C,b_C}=\frac{(S\otimes T)\psi}{\lVert(S\otimes T)\psi\rVert_2},
$$

where the denominator is the Hilbert-space norm of the nonzero branch vector.

## Depends on

- [Finite entangled games and threshold repetition values](finite-entangled-threshold-value.md)
- [Coarse-grained measurements for checked answers](checked-answer-coarse-grained-povm.md)

## Proof depends on

None.

## Sources

- Henry Yuen, "A Parallel Repetition Theorem for All Entangled Games", ICALP (2016), LIPIcs 55, Article 77, doi:10.4230/LIPIcs.ICALP.2016.77, Section 3, symmetric-form reduction, p. 77:7, and Section 3.3, unitary factors and states, p. 77:11.

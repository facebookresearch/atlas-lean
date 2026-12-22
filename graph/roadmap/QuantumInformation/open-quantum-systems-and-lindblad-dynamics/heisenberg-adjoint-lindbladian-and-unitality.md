# Heisenberg adjoint Lindbladian and unitality

The Hilbert–Schmidt dual $\mathcal{L}^*$ of a finite-dimensional GKSL generator on $M_d(\mathbb{C})$ takes the Heisenberg form $\mathcal{L}^*(A) = i[H, A] + \sum_k \gamma_k (L_k^\dagger A L_k - \frac{1}{2}\{L_k^\dagger L_k, A\})$, annihilates the identity ($\mathcal{L}^*(I) = 0$), and generates a unital completely positive semigroup $\mathcal{E}_t^*$ obeying the Kadison inequality.

Let $\mathcal{L}(\rho) = -i[H, \rho] + \sum_{k=1}^{m} \gamma_k (L_k \rho L_k^\dagger - \frac{1}{2}\{L_k^\dagger L_k, \rho\})$ be a GKSL generator on $M_d(\mathbb{C})$ ($1 \le d < \infty$) with $H = H^\dagger$ and $\gamma_k \ge 0$.

**(1) Dual Heisenberg generator and unitality of the semigroup.** (Nigro 2019, Section 2, dual LGKS equation.) The dual generator $\mathcal{L}^* : M_d(\mathbb{C}) \to M_d(\mathbb{C})$ characterized by $\operatorname{Tr}(\mathcal{L}(\rho)\, A) = \operatorname{Tr}(\rho\, \mathcal{L}^*(A))$ for all $\rho, A \in M_d(\mathbb{C})$ describes the Heisenberg-picture evolution of observables and is given by

$$
\mathcal{L}^*(A) = i[H, A] + \sum_{k=1}^{m} \gamma_k \left(L_k^\dagger A L_k - \frac{1}{2}\{L_k^\dagger L_k, A\}\right).
$$

The generator annihilates the identity, $\mathcal{L}^*(I) = 0$, equivalently the dual semigroup $\mathcal{E}_t^* = e^{t\mathcal{L}^*}$ is unital ($\mathcal{E}_t^*(I) = I$ for all $t \ge 0$, dual to Schrödinger trace preservation), and $\mathcal{L}^*(A^\dagger) = \mathcal{L}^*(A)^\dagger$.

**(2) Kadison inequality for the Heisenberg semigroup.** (Baumgartner–Narnhofer–Thirring 2008, Part I, Eq. (22) and Appendix 6.1, Proposition 18.) Because each $\mathcal{E}_t^* = e^{t\mathcal{L}^*}$ ($t \ge 0$) is a unital completely positive map on $M_d(\mathbb{C})$, for every $A \in M_d(\mathbb{C})$ and every $t \ge 0$,

$$
\mathcal{E}_t^*(A^\dagger A) \ge \mathcal{E}_t^*(A^\dagger)\, \mathcal{E}_t^*(A).
$$

**(3) Conserved observables.** An observable $J \in M_d(\mathbb{C})$ is conserved along every trajectory ($\operatorname{Tr}(J \mathcal{E}_t(\rho)) = \operatorname{Tr}(J \rho)$ for all $\rho$ and all $t \ge 0$) if and only if $\mathcal{L}^*(J) = 0$.

## Proof sketch

Cyclicity of the trace in $\operatorname{Tr}(\mathcal{L}(\rho)\, A) = \operatorname{Tr}(\rho\, \mathcal{L}^*(A))$ gives $\operatorname{Tr}(-i[H, \rho] A) = \operatorname{Tr}(\rho\, i[H, A])$ and $\operatorname{Tr}(L_k \rho L_k^\dagger A) = \operatorname{Tr}(\rho\, L_k^\dagger A L_k)$, yielding the formula for $\mathcal{L}^*$ and $\mathcal{L}^*(I) = 0$ immediately. Writing the unital completely positive map $\mathcal{E}_t^*$ via Stinespring dilation as $\mathcal{E}_t^*(A) = V^* \pi(A) V$ with $V^* V = I$ (so $V V^* \le I$) gives $\mathcal{E}_t^*(A^\dagger)\mathcal{E}_t^*(A) = V^* \pi(A^\dagger) V V^* \pi(A) V \le V^* \pi(A^\dagger A) V = \mathcal{E}_t^*(A^\dagger A)$ for all $t \ge 0$ (Baumgartner–Narnhofer–Thirring 2008, Appendix 6.1, Proposition 18).

## Depends on

- [Gorini–Kossakowski–Sudarshan–Lindblad (GKSL) generator theorem](gksl-lindblad-generator-theorem.md)

## Proof depends on

- [Gorini–Kossakowski–Sudarshan–Lindblad (GKSL) generator theorem](gksl-lindblad-generator-theorem.md)
- [Stinespring dilation theorem](../../Analysis/operator-algebras/completely-positive-maps-and-kraus-families/stinespring-dilation.md)

## Sources

- D. Nigro, *On the uniqueness of the steady-state solution of the Lindblad–Gorini–Kossakowski–Sudarshan equation*, J. Stat. Mech. (2019), 043202 (`arXiv:1803.06279`), Section 2. [https://doi.org/10.1088/1742-5468/ab0c1c](https://doi.org/10.1088/1742-5468/ab0c1c), [https://arxiv.org/abs/1803.06279](https://arxiv.org/abs/1803.06279)
- B. Baumgartner, H. Narnhofer and W. Thirring, *Analysis of quantum semigroups with GKS–Lindblad generators I. Simple generators*, J. Phys. A: Math. Theor. 41 (2008), 065201 (`arXiv:0710.5385`), Eq. (22) and Appendix 6.1, Proposition 18. [https://doi.org/10.1088/1751-8113/41/6/065201](https://doi.org/10.1088/1751-8113/41/6/065201), [https://arxiv.org/abs/0710.5385](https://arxiv.org/abs/0710.5385)
- G. Lindblad, *On the generators of quantum dynamical semigroups*, Commun. Math. Phys. 48 (1976), 119–130, Section 3. [https://doi.org/10.1007/BF01608499](https://doi.org/10.1007/BF01608499)

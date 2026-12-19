# Stationary states, Frigerio uniqueness, and Evans irreducibility

Every finite-dimensional quantum dynamical semigroup admits a stationary state; when a faithful stationary state exists, uniqueness is equivalent to triviality of $\{H, L_k, L_k^\dagger\}'$, while Evans irreducibility (absence of nontrivial conserved projections) is characterized by triviality of that commutant without alone implying uniqueness.

Let $\mathcal{L}(\rho) = -i[H, \rho] + \sum_{k=1}^{m} \gamma_k \mathcal{D}[L_k](\rho)$ be a GKSL generator on $M_d(\mathbb{C})$ ($1 \le d < \infty$) with $H = H^\dagger$ and $\gamma_k > 0$, generating the Schrödinger semigroup $\mathcal{E}_t = e^{t\mathcal{L}}$ and Heisenberg dual $\mathcal{E}_t^* = e^{t\mathcal{L}^*}$.

**(1) Existence of stationary states.** (Rivas–Huelga 2012, Section 5.4, Theorem 5.3; Baumgartner–Narnhofer 2008, Part II, Proposition 5.) The set of density matrices $\mathcal{S}(\mathbb{C}^d) = \{\rho \in M_d(\mathbb{C}) : \rho \ge 0,\, \operatorname{Tr}\rho = 1\}$ contains at least one stationary state $\rho_\infty$ satisfying $\mathcal{L}(\rho_\infty) = 0$ (equivalently $\mathcal{E}_t(\rho_\infty) = \rho_\infty$ for all $t \ge 0$).

**(2) Frigerio's uniqueness criterion under a faithful invariant state.** (Frigerio 1977, Theorem 1; reviewed in Nigro 2019, Section 3, and Zhang–Barthel 2024, Section 2, Theorem 2.2.) Suppose the dynamical semigroup admits a *faithful* (full-rank, strictly positive) stationary state. Then the stationary state is unique if and only if the commutant of the Hamiltonian and jump operators is trivial:

$$
\{H, L_1, \dots, L_m, L_1^\dagger, \dots, L_m^\dagger\}' = \mathbb{C} I.
$$

**(3) Evans' theorem on conserved projections and Evans irreducibility.** (Evans 1977, Theorem 4.1; reviewed in Nigro 2019, Section 3, and Zhang–Barthel 2024, Section 2, Theorem 2.1 and Section 3, Definition 3.1.) Under the Schrödinger convention $\mathcal{L}(\rho) = -i[H, \rho] + \sum_k \gamma_k \mathcal{D}[L_k](\rho)$, the dual generator takes the form $\mathcal{L}^*(X) = V(X) + K^\dagger X + X K$ with $V(X) = \sum_{k=1}^{m} \gamma_k L_k^\dagger X L_k$ and $K = -iH - \frac{1}{2} V(I)$ (so that $K^\dagger X + X K = +i[H, X] - \frac{1}{2}\{V(I), X\}$; note that Nigro's Eq. (22) uses the opposite Hamiltonian sign convention relative to Eq. (8)). Call an orthogonal projection $P = P^\dagger = P^2$ *conserved* (or *Evans-reducing*) if $\mathcal{E}_t^*(P) = P$ for all $t \ge 0$ (equivalently $\mathcal{L}^*(P) = 0$), and call the semigroup *Evans irreducible* if the only conserved projections are $0$ and $I$. A projection $P$ is conserved if and only if $P \in \{H, L_1, \dots, L_m, L_1^\dagger, \dots, L_m^\dagger\}'$; hence the semigroup is Evans irreducible if and only if

$$
\{H, L_1, \dots, L_m, L_1^\dagger, \dots, L_m^\dagger\}' = \mathbb{C} I.
$$

Without a faithful stationary state, Evans irreducibility does not imply uniqueness of the stationary state or absence of proper invariant subspaces (Davies irreducibility; see Zhang–Barthel 2024, Section 2, Example 2.1, and Section 3, Definition 3.1).

## Proof sketch

For (1), take any initial state $\rho(0)$ and form the Cesàro ergodic average $\bar{\rho} = \lim_{T \to \infty} \frac{1}{T}\int_0^T e^{\mathcal{L}\tau}\rho(0)\,d\tau$ (Rivas–Huelga 2012, Section 5.4, Theorem 5.3); since each $e^{\mathcal{L}\tau}$ is a CPTP trace-norm contraction on finite-dimensional $M_d(\mathbb{C})$, $\bar{\rho}$ is a state satisfying $e^{\mathcal{L}\tau}\bar{\rho} = \bar{\rho}$ for all $\tau \ge 0$. For (3), if $P = P^\dagger = P^2$ satisfies $\mathcal{L}^*(P) = 0$, the dissipation-form identity $\mathcal{L}^*(P^\dagger P) - \mathcal{L}^*(P^\dagger)P - P^\dagger\mathcal{L}^*(P) = \sum_{k=1}^m \gamma_k [L_k, P]^\dagger [L_k, P] = 0$ with $\gamma_k > 0$ forces $[P, L_k] = [P, L_k^\dagger] = 0$ and then $i[H, P] = \mathcal{L}^*(P) = 0$; the converse is immediate by substitution (Zhang–Barthel 2024, Section 2, Theorem 2.1). For (2), combine the commutant characterization of fixed points under a faithful invariant state (Frigerio 1977; Nigro 2019, Section 3).

## Depends on

- [Gorini–Kossakowski–Sudarshan–Lindblad (GKSL) generator theorem](gksl-lindblad-generator-theorem.md)
- [Heisenberg adjoint Lindbladian and unitality](heisenberg-adjoint-lindbladian-and-unitality.md)

## Proof depends on

- [Gorini–Kossakowski–Sudarshan–Lindblad (GKSL) generator theorem](gksl-lindblad-generator-theorem.md)
- [Heisenberg adjoint Lindbladian and unitality](heisenberg-adjoint-lindbladian-and-unitality.md)

## Sources

- Á. Rivas and S. F. Huelga, *Open Quantum Systems: An Introduction*, Springer, 2012 (`arXiv:1104.5242`), Section 5.4, Theorem 5.3. [https://doi.org/10.1007/978-3-642-23354-8](https://doi.org/10.1007/978-3-642-23354-8), [https://arxiv.org/abs/1104.5242](https://arxiv.org/abs/1104.5242)
- Y. Zhang and T. Barthel, *Criteria for Davies irreducibility of Markovian quantum dynamics*, J. Phys. A: Math. Theor. 57 (2024), 115301 (`arXiv:2310.17641v4`), Section 2 (Theorem 2.1, Example 2.1, Theorem 2.2) and Section 3 (Definition 3.1). [https://doi.org/10.1088/1751-8121/ad2a1d](https://doi.org/10.1088/1751-8121/ad2a1d), [https://arxiv.org/abs/2310.17641v4](https://arxiv.org/abs/2310.17641v4)
- D. Nigro, *On the uniqueness of the steady-state solution of the Lindblad–Gorini–Kossakowski–Sudarshan equation*, J. Stat. Mech. (2019), 043202 (`arXiv:1803.06279`), Section 3. [https://doi.org/10.1088/1742-5468/ab0c1c](https://doi.org/10.1088/1742-5468/ab0c1c), [https://arxiv.org/abs/1803.06279](https://arxiv.org/abs/1803.06279)
- B. Baumgartner and H. Narnhofer, *Analysis of quantum semigroups with GKS–Lindblad generators II. General*, J. Phys. A: Math. Theor. 41 (2008), 395303 (`arXiv:0806.3164`), Proposition 5. [https://doi.org/10.1088/1751-8113/41/39/395303](https://doi.org/10.1088/1751-8113/41/39/395303), [https://arxiv.org/abs/0806.3164](https://arxiv.org/abs/0806.3164)
- D. E. Evans, *Irreducible quantum dynamical semigroups*, Commun. Math. Phys. 54 (1977), 293–297, Theorem 4.1. [https://doi.org/10.1007/BF01614091](https://doi.org/10.1007/BF01614091)
- A. Frigerio, *Quantum dynamical semigroups and approach to equilibrium*, Lett. Math. Phys. 2 (1977), 79–87, Theorem 1. [https://doi.org/10.1007/BF00398571](https://doi.org/10.1007/BF00398571)

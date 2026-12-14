# Finite-dimensional KMS states coincide with Gibbs states

On the matrix algebra $M_n(\mathbb{C})$ with Heisenberg dynamics $\tau_t(A) = e^{itH} A e^{-itH}$, a state $\omega$ satisfies the $(\tau, \beta)$-KMS condition if and only if it is the unique Gibbs state $\omega(A) = Z^{-1} \operatorname{tr}(e^{-\beta H} A)$.

Let $n \ge 1$, $\mathcal{A} = M_n(\mathbb{C})$, $H \in M_n(\mathbb{C})$ be Hermitian ($H^* = H$), and fix $\beta \in \mathbb{R} \setminus \{0\}$. Define the unitary Heisenberg automorphism group $\tau_t(A) = e^{itH} A e^{-itH}$ ($t \in \mathbb{R}$), which extends analytically to $\tau_z(A) = e^{izH} A e^{-izH}$ for all $z \in \mathbb{C}$.

**Theorem.** A state $\omega$ on $M_n(\mathbb{C})$ is a $(\tau, \beta)$-KMS state if and only if

$$
\omega(A) = \frac{\operatorname{tr}(e^{-\beta H} A)}{\operatorname{tr}(e^{-\beta H})}
\qquad \text{for all } A \in M_n(\mathbb{C}).
$$

In particular, on $M_n(\mathbb{C})$ every Hermitian Hamiltonian admits a unique $(\tau, \beta)$-KMS state for every $\beta \in \mathbb{R}$, and for $\beta > 0$ this state coincides with the unique minimizer of the quantum Gibbs variational principle (and for general $\beta \in \mathbb{R}$ minimizes $\beta\operatorname{tr}(\rho H) - S(\rho)$).

The proof represents $\omega(A) = \operatorname{tr}(\rho A)$ for a unique density matrix $\rho \ge 0$ ($\operatorname{tr}\rho = 1$). Since every $B \in M_n(\mathbb{C})$ is entire analytic, the KMS identity

$$
\operatorname{tr}\big(\rho A e^{-\beta H} B e^{\beta H}\big) = \operatorname{tr}(\rho B A)
$$

for all $A, B$ forces $e^{\beta H} \rho$ to commute with all of $M_n(\mathbb{C})$, hence $e^{\beta H} \rho = c I_n$, and normalization fixes $c = \operatorname{tr}(e^{-\beta H})^{-1}$.

## Depends on

- [Kubo–Martin–Schwinger (KMS) state on a C*-dynamical system](kms-state-condition.md): $(\tau, \beta)$-KMS condition and analytic-element characterization
- [Gibbs variational principle for density operators](../../../Physics/thermodynamics-and-heat-transfer/foundations-of-statistical-mechanics/gibbs-variational-principle-for-density-operators.md): finite-dimensional quantum Gibbs density operator $e^{-\beta H}/Z$

## Proof depends on

- [Kubo–Martin–Schwinger (KMS) state on a C*-dynamical system](kms-state-condition.md): analytic-element KMS equation $\omega(A\tau_{i\beta}(B)) = \omega(BA)$
- [Gibbs variational principle for density operators](../../../Physics/thermodynamics-and-heat-transfer/foundations-of-statistical-mechanics/gibbs-variational-principle-for-density-operators.md): trace positivity and normalization of $e^{-\beta H}$

## Sources

- O. Bratteli and D. W. Robinson, *Operator Algebras and Quantum Statistical Mechanics 2*, 2nd ed., Springer, 1997, §5.3.1 (The KMS Condition), [doi:10.1007/978-3-662-03444-6](https://doi.org/10.1007/978-3-662-03444-6).
- R. Haag, N. M. Hugenholtz, and M. Winnink, "On the equilibrium states in quantum statistical mechanics", *Communications in Mathematical Physics* 5 (1967), 215–236, §III, eqs. (3.26)–(3.32), [doi:10.1007/BF01646342](https://doi.org/10.1007/BF01646342).

# C*-dynamical system and analytic elements

A $C^*$-dynamical system $(\mathcal{A}, \tau)$ consists of a unital $C^*$-algebra $\mathcal{A}$ and a strongly continuous one-parameter group $\tau : \mathbb{R} \to \operatorname{Aut}(\mathcal{A})$ of $*$-automorphisms modeling Heisenberg time evolution.

Let $\mathcal{A}$ be a unital complex $C^*$-algebra with identity $1$.

1. **$C^*$-dynamical system.** A *$C^*$-dynamical system* is a pair $(\mathcal{A}, \tau)$, where $\tau : \mathbb{R} \to \operatorname{Aut}(\mathcal{A})$ is a group homomorphism into the $*$-automorphisms of $\mathcal{A}$ ($\tau_0 = \mathrm{id}$, $\tau_{s+t} = \tau_s \circ \tau_t$, $\tau_t(AB) = \tau_t(A)\tau_t(B)$, $\tau_t(A^*) = \tau_t(A)^*$) that is *strongly continuous*: for every $A \in \mathcal{A}$, the map $t \mapsto \tau_t(A)$ is continuous from $\mathbb{R}$ to $\mathcal{A}$ in the $C^*$-norm.

2. **Entire $\tau$-analytic elements.** An element $A \in \mathcal{A}$ is *entire analytic* for $\tau$ (written $A \in \mathcal{A}_\tau$) if there exists a norm-analytic function $z \mapsto \tau_z(A)$ from $\mathbb{C}$ to $\mathcal{A}$ agreeing with $\tau_t(A)$ for all $t \in \mathbb{R}$. By Gaussian smoothing

$$
A_n = \sqrt{\frac{n}{\pi}} \int_{-\infty}^{\infty} e^{-n t^2}\, \tau_t(A)\, dt,
$$

the $*$-subalgebra $\mathcal{A}_\tau$ is norm-dense in $\mathcal{A}$, and $\tau_z(A)^* = \tau_{\bar{z}}(A^*)$ for all $A \in \mathcal{A}_\tau$ and $z \in \mathbb{C}$.

3. **States.** A *state* on $\mathcal{A}$ is a positive complex-linear functional $\omega : \mathcal{A} \to \mathbb{C}$ with $\omega(1) = 1$; every state is automatically bounded with $\|\omega\| = 1$.

## Depends on

- [States on star-ordered algebras, state-dependent norm and approximation](../../../QuantumInformation/quantum-foundations/states-and-measurements-on-operator-algebras/algebraic-states-and-state-dependent-norm.md): states on unital $C^*$-algebras

## Proof depends on

- [States on star-ordered algebras, state-dependent norm and approximation](../../../QuantumInformation/quantum-foundations/states-and-measurements-on-operator-algebras/algebraic-states-and-state-dependent-norm.md): norm continuity of positive normalized linear functionals

## Sources

- O. Bratteli and D. W. Robinson, *Operator Algebras and Quantum Statistical Mechanics 1*, 2nd ed., Springer, 1987, §2.5.3 and Definition 2.7.1, [doi:10.1007/978-3-662-02520-8](https://doi.org/10.1007/978-3-662-02520-8).
- O. Bratteli and D. W. Robinson, *Operator Algebras and Quantum Statistical Mechanics 2*, 2nd ed., Springer, 1997, §5.3.1, [doi:10.1007/978-3-662-03444-6](https://doi.org/10.1007/978-3-662-03444-6).

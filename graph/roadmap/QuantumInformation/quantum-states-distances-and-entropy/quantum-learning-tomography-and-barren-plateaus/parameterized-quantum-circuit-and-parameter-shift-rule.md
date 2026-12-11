# Parameterized quantum circuit cost landscape and parameter-shift rule

For a parameterized quantum circuit whose Hermitian generator $G_k$ has two distinct eigenvalues separated by $2r > 0$, the exact cost derivative $\partial_{\theta_k} C(\boldsymbol{\theta})$ equals $r\bigl(C(\boldsymbol{\theta} + \frac{\pi}{4r}\mathbf{e}_k) - C(\boldsymbol{\theta} - \frac{\pi}{4r}\mathbf{e}_k)\bigr)$.

Let $\mathcal{H} = (\mathbb{C}^2)^{\otimes n}$ ($n \ge 1$), let $\rho_0$ be an initial density operator, let $O$ be a Hermitian cost observable, and let $U(\boldsymbol{\theta}) = U_+(\boldsymbol{\theta})\, e^{-i\theta_k G_k}\, U_-(\boldsymbol{\theta})$ be a parameterized unitary circuit with $\boldsymbol{\theta} \in \mathbb{R}^L$ ($L \ge 1$) where the factors $U_+$ and $U_-$ do not depend on $\theta_k$ and $G_k$ is a Hermitian generator. Define the cost function

$$
C(\boldsymbol{\theta}) = \operatorname{Tr}\!\Bigl(O\, U(\boldsymbol{\theta})\, \rho_0\, U(\boldsymbol{\theta})^\dagger\Bigr).
$$

(Schuld–Bergholm–Gogolin–Izaac–Killoran 2019) Suppose $G_k$ has exactly two distinct eigenvalues $\lambda_+ > \lambda_-$ (equivalently, shifting by the scalar $\frac{\lambda_+ + \lambda_-}{2} I$, $G_k = c I + r P_k$ where $P_k^2 = I$ and $r = \frac{\lambda_+ - \lambda_-}{2} > 0$, as holds for every Pauli-string rotation with $r = 1/2$ for $e^{-i\theta P/2}$ or $r = 1$ for $e^{-i\theta P}$). Then for every $\boldsymbol{\theta} \in \mathbb{R}^L$ and every shift $s \in \mathbb{R}$ with $\sin(2 r s) \neq 0$,

$$
\frac{\partial C(\boldsymbol{\theta})}{\partial \theta_k} = \frac{r}{\sin(2 r s)}\Bigl(C(\boldsymbol{\theta} + s \mathbf{e}_k) - C(\boldsymbol{\theta} - s \mathbf{e}_k)\Bigr).
$$

Choosing the variance-minimizing shift $s = \frac{\pi}{4r}$ gives the standard *two-point parameter-shift rule*:

$$
\frac{\partial C(\boldsymbol{\theta})}{\partial \theta_k} = r\left[C\!\left(\boldsymbol{\theta} + \frac{\pi}{4r}\mathbf{e}_k\right) - C\!\left(\boldsymbol{\theta} - \frac{\pi}{4r}\mathbf{e}_k\right)\right]
$$

(for Pauli rotations $e^{-i\theta_k P_k / 2}$, $r = 1/2$ and the shift is $\pi/2$, yielding $\frac{1}{2}[C(\boldsymbol{\theta} + \frac{\pi}{2}\mathbf{e}_k) - C(\boldsymbol{\theta} - \frac{\pi}{2}\mathbf{e}_k)]$).

## Proof sketch

Write $\tilde{\rho} = U_- \rho_0 U_-^\dagger$ and $\tilde{O} = U_+^\dagger O U_+$, and absorb the global phase $c I$ so $G_k = r P_k$ with $P_k^2 = I$. Then $e^{-i\theta G_k} = \cos(r\theta) I - i\sin(r\theta) P_k$, so $f(\theta) = \operatorname{Tr}(\tilde{O} e^{-i\theta G_k} \tilde{\rho} e^{i\theta G_k}) = a_0 + a_1 \cos(2 r \theta) + b_1 \sin(2 r \theta)$ is a first-order trigonometric polynomial of frequency $2r$. Differentiating gives $f'(\theta) = 2r(-a_1 \sin(2r\theta) + b_1 \cos(2r\theta))$, while $f(\theta + s) - f(\theta - s) = 2\sin(2rs)(-a_1 \sin(2r\theta) + b_1 \cos(2r\theta)) = \frac{\sin(2rs)}{r} f'(\theta)$.

## Depends on

- [Time evolution by a Hermitian Hamiltonian is unitary](../../../Physics/quantum-mechanics/postulates-of-finite-dimensional-quantum-mechani/unitary-time-evolution.md)
- [Density matrices, pure states and reduced states](../density-matrices-and-fidelity/density-matrices-and-reduced-states.md)

## Proof depends on

- [Time evolution by a Hermitian Hamiltonian is unitary](../../../Physics/quantum-mechanics/postulates-of-finite-dimensional-quantum-mechani/unitary-time-evolution.md)

## Sources

- M. Schuld, V. Bergholm, C. Gogolin, J. Izaac and N. Killoran, *Evaluating analytic gradients on quantum hardware*, Phys. Rev. A 99 (2019), 032331, Section II, equations (5)–(9). <https://doi.org/10.1103/PhysRevA.99.032331>

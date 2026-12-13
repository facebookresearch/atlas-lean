# Maximum quantum Fisher information of a single probe

For a Hermitian generator $h$ with extreme eigenvalues $\lambda_{\max} > \lambda_{\min}$, every single-probe state has $F_Q(e^{-i\theta h}\rho e^{i\theta h}) \le (\lambda_{\max} - \lambda_{\min})^2$, with equality for an equal superposition of the extreme eigenvectors.

Let $h$ be a Hermitian operator on a finite-dimensional Hilbert space $\mathcal{H}$ ($\dim \mathcal{H} \ge 2$) with extreme eigenvalues $\lambda_{\max} > \lambda_{\min}$ and eigenvectors $|\lambda_{\max}\rangle, |\lambda_{\min}\rangle$, and put $\Delta h = \lambda_{\max} - \lambda_{\min}$.

(Giovannetti–Lloyd–Maccone 2006) For every single-probe state $\rho$ on $\mathcal{H}$, $F_Q(e^{-i\theta h}\rho e^{i\theta h}) \le 4 \max_{|\psi\rangle} \operatorname{Var}_{|\psi\rangle}(h) = (\Delta h)^2$, attained by $|\psi_+\rangle = \frac{1}{\sqrt{2}}(|\lambda_{\max}\rangle + |\lambda_{\min}\rangle)$.

## Proof sketch

For a pure state $|\psi\rangle$, Popoviciu's variance inequality gives $\operatorname{Var}_{|\psi\rangle}(h) \le \frac{1}{4}(\Delta h)^2$, with equality on $\frac{1}{\sqrt{2}}(|\lambda_{\max}\rangle + |\lambda_{\min}\rangle)$, so $F_Q = 4\operatorname{Var}_{|\psi\rangle}(h) \le (\Delta h)^2$; convexity extends this to mixed states.

## Depends on

- [Quantum Fisher information of a pure unitary family](quantum-fisher-information-of-a-pure-unitary-family.md)

## Proof depends on

- [Quantum Fisher information of a pure unitary family](quantum-fisher-information-of-a-pure-unitary-family.md)
- [Convexity of quantum Fisher information](convexity-of-quantum-fisher-information.md)

## Sources

- V. Giovannetti, S. Lloyd and L. Maccone, *Quantum metrology*, Phys. Rev. Lett. 96 (2006), 010401, equations (1)–(6). <https://doi.org/10.1103/PhysRevLett.96.010401>

# Short-lag covariance slope under linear regression

**Lemma (quadratic-entropy form of Onsager, §4, Eq. (4.7)).** Let $m$ be a positive integer, let $g\in\mathbb{R}^{m\times m}$ be symmetric positive definite, let $L\in\mathbb{R}^{m\times m}$ be a constant transport matrix, and let $k_B>0$ be Boltzmann's constant. Let $A=\alpha(0)$ be the random vector of equilibrium deviations at time zero, with density $Z^{-1}\exp(-a^\mathsf{T}ga/(2k_B))$ at $a\in\mathbb{R}^m$, where $Z$ is the normalizing constant. Write $\mathbb{E}$ for expectation with respect to this law. The entropy deviation is $\Delta S(a)=-\tfrac12 a^\mathsf{T}ga$, and its conjugate force is $X(a)=-ga$.

For a prescribed initial deviation $a$, assume that the mean regression at lag $\tau\ge 0$, denoted $\bar\alpha(\tau;a)$, satisfies

$$
\frac{d}{d\tau}\bar\alpha(\tau;a)=L X(\bar\alpha(\tau;a))=-Lg\bar\alpha(\tau;a),\qquad \bar\alpha(0;a)=a.
$$

Define the regression lag-covariance matrix by $C^{\mathrm{reg}}(\tau)=\mathbb{E}[A\bar\alpha(\tau;A)^\mathsf{T}]$, so that $C_{ij}^{\mathrm{reg}}(\tau)=\mathbb{E}[A_i\bar\alpha_j(\tau;A)]$ for $1\le i,j\le m$. Then, for every such pair $i,j$,

$$
\left.\frac{d}{d\tau} C_{ij}^{\mathrm{reg}}(\tau)\right|_{\tau=0^+}=-k_B L_{ji}.
$$

## Proof

The Gaussian density has finite second moments by positive definiteness of $g$. The Gaussian fluctuation–force identity gives $\mathbb{E}[A X(A)^\mathsf{T}]=-k_B I_m$, where $I_m$ is the identity matrix. Since $X(A)=-gA$ and $g$ is symmetric, the same expectation is $-C^{\mathrm{reg}}(0)g$. Hence $C^{\mathrm{reg}}(0)=k_B g^{-1}$.

Solving the constant-coefficient regression equation gives $\bar\alpha(\tau;a)=\exp(-\tau Lg)a$, where $\exp$ denotes the matrix exponential. Transposing and taking the deterministic matrix factor outside the expectation gives

$$
C^{\mathrm{reg}}(\tau)=C^{\mathrm{reg}}(0)\exp(-\tau gL^\mathsf{T}).
$$

The right derivative at zero is therefore $-C^{\mathrm{reg}}(0)gL^\mathsf{T}=-k_B L^\mathsf{T}$. Its $(i,j)$ entry is the stated slope. The differentiation is of the explicit matrix formula, not of an expectation or of individual microscopic trajectories.

## Depends on

- [Linear phenomenological transport laws and second-law positive semidefiniteness](linear-phenomenological-transport-and-positive-semidefiniteness.md)

## Proof depends on

- [Gaussian equilibrium fluctuation–force identity](gaussian-equilibrium-fluctuation-force-identity.md)

## Sources

- L. Onsager, “Reciprocal Relations in Irreversible Processes. II,” *Physical Review* 38, 2265–2279 (1931), §1, p. 2269, Eq. (1.11) for the linear transport law; §2, pp. 2272–2273, Eq. (2.5) and Eqs. (2.8a)–(2.12) for the equilibrium weight, mixed moments, and quadratic entropy model; §3, p. 2274, Eq. (3.1) for regression from prescribed deviations; §4, pp. 2275–2276, Eqs. (4.1), (4.4), and (4.7) for the lag covariance, its regression law, and its short-lag coefficient. [doi.org](https://doi.org/10.1103/PhysRev.38.2265).

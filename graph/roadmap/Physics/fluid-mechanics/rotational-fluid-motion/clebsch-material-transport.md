# Material transport of Clebsch potentials

Consider a material patch of an inviscid fluid in three dimensions. Let $X(a,t)$ locate the particle labelled by its initial position $a$, with $X(a,0)=a$ and $V(a,t)=\partial_t X(a,t)=u(X(a,t),t)$ for velocity $u$. Assume $X$ is $C^2$ on an open set of labels over an open time interval containing zero, and that $X(\cdot,t)$ is a diffeomorphism onto its image.

Write $p,\rho,\Phi$ for the pressure, density and body-force potential per unit mass evaluated on the particle. Assume $p,\Phi$ are $C^1$, $\rho=R(p)>0$ for continuous $R$ (possibly constant), and the Lagrangian momentum equation holds:

$$
(D_aX)^{\mathsf T}\partial_t V=-\nabla_a\Phi-\rho^{-1}\nabla_a p .
$$

On each connected component of the label set, choose a pressure interval containing every pressure attained there throughout the motion, with $R>0$ on that interval. Choose $h$ with $h'=1/R$ there and put

$$
\chi(a,t)=\int_0^t\left[h(p(a,s))+\Phi(a,s)-\tfrac12|V(a,s)|^2\right]ds .
$$

Suppose the initial velocity has a Clebsch representation with differentiable scalar potentials $\phi_0,\lambda_0,\mu_0$:

$$
u(a,0)=-\nabla_a\phi_0(a)+\lambda_0(a)\nabla_a\mu_0(a).
$$

Define scalar fields $\phi,\lambda,\mu$ on the moving patch by

$$
\begin{aligned}
\phi(X(a,t),t)&=\phi_0(a)+\chi(a,t),\\
\lambda(X(a,t),t)&=\lambda_0(a),\\
\mu(X(a,t),t)&=\mu_0(a).
\end{aligned}
$$

Then at each time the velocity has the representation

$$
u(x,t)=-\nabla_x\phi(x,t)+\lambda(x,t)\nabla_x\mu(x,t).
$$

## Depends on

- [Spatial gradient](../../../Analysis/partial-differential-equations/singularity-formation-for-the-euler-equations/space-grad.md)

## Proof depends on

- [Weber's transformation of the Lagrangian equations](weber-transformation.md)

## Remarks

The source's claims beyond the statement above. For the construction of initial potentials from regular vortex-line labels see the [local Clebsch representation](local-clebsch-representation.md) (Art. 167 (1)–(7), p. 248).

## Sources

- H. Lamb, [*Hydrodynamics*](https://archive.org/details/hydrodynamics00lamb), 6th ed. (1932), Dover printing (1945), Art. 13, pp. 12–13; Art. 15 (1)–(3) and footnote, pp. 14–15; Art. 167 (1)–(10) and continuation on p. 249, pp. 248–249.

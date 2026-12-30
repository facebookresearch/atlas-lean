# Weber's transformation of the Lagrangian equations

Label each particle of an inviscid fluid by its position $a$ at time zero. On an open set of labels in $\mathbb R^3$ and an open time interval containing zero, let $X(a,t)$ denote the particle position, $V=\partial_t X$ its velocity and $F=D_a X$ the deformation gradient. Thus $X(a,0)=a$. Write $p$ and $\rho$ for pressure and density evaluated on the particle, and $\Phi$ for the potential there of the body force per unit mass (the negative spatial gradient of the potential).

Take $X$ of class $C^2$ and $p,\Phi$ of class $C^1$ in labels and time. Assume the Lagrangian momentum equation

$$
F^{\mathsf T}\partial_t V=-\nabla_a\Phi-\frac{1}{\rho}\nabla_a p,
$$

where $\nabla_a$ differentiates at fixed time. Suppose $\rho=R(p)>0$ with $R$ continuous, including constant density. On each connected component of the label set, choose a pressure interval containing every pressure attained there throughout the motion, with $R>0$ on that interval. Let $h$ be a primitive of $1/R$ there. Define

$$
\chi(a,t)=\int_0^t\left[h(p(a,s))+\Phi(a,s)-\tfrac12|V(a,s)|^2\right]ds .
$$

Then the momentum equations integrated once in time are

$$
F(a,t)^{\mathsf T}V(a,t)=V(a,0)-\nabla_a\chi(a,t).
$$

## Depends on

- [Spatial gradient](../../../Analysis/partial-differential-equations/singularity-formation-for-the-euler-equations/space-grad.md)

## Proof depends on

- [Symmetry of mixed partial derivatives](../../../Analysis/real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/iterated-partial-deriv-commute.md)
- [Parameter derivative of a fixed-interval integral](../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-a-fixed-interval-integral.md)
- [Fundamental theorem of calculus for absolutely continuous functions](../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md)

## Remarks

The source's claims beyond the statement above. Lamb retains the mass balance $\rho(a,t)\det F(a,t)=\rho(a,0)$ alongside the integrated momentum equations in the full system (Art. 14 (1), p. 14; Art. 15 (2)–(3) and accompanying text, pp. 14–15).

## Sources

- H. Lamb, [*Hydrodynamics*](https://archive.org/details/hydrodynamics00lamb), 6th ed. (1932), Dover printing (1945), Art. 10 (1), p. 8; Art. 13, pp. 12–13 (unnumbered equations); Art. 14 (1), p. 14; Art. 15 (1)–(3) and footnote, pp. 14–15.

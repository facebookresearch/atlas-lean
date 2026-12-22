# Symplectic vector fields and Cartan's magic formula

A smooth vector field on a symplectic manifold preserves the symplectic form under its local flow if and only if its contraction with the symplectic form is closed, as follows from Cartan's magic formula.

Let $(M, \omega)$ be a symplectic manifold of dimension $2n$ ($n \ge 1$). Applying [Cartan's magic formula on smooth manifolds](../../../vector-bundles/covariant-derivatives-and-affine-connections/parallel-transport-and-lie-derivatives/cartan-magic-formula-on-manifolds.md) to $\omega$:

1. Because $d\omega = 0$, a smooth vector field $X$ is **symplectic** (meaning $\mathcal L_X \omega = 0$, equivalently its local flow $\psi_t$ satisfies $\psi_t^*\omega = \omega$ wherever defined) if and only if the $1$-form $\iota_X \omega$ is closed: $d(\iota_X \omega) = 0$.
2. For a smooth time-dependent family of symplectic forms $\omega_t$ ($t \in [0, 1]$) and a smooth time-dependent vector field $X_t$ generating an isotopy $\psi_t$ with $\psi_0 = \operatorname{id}_M$ and $\frac{d}{dt}\psi_t = X_t \circ \psi_t$, the pullback derivative obeys

    $$
    \frac{d}{dt}(\psi_t^*\omega_t) = \psi_t^*\!\left(\frac{d\omega_t}{dt} + d(\iota_{X_t}\omega_t)\right).
    $$

## Depends on

- [Symplectic manifold and symplectomorphism](symplectic-manifold-and-symplectomorphism.md)
- [Cartan's magic formula on smooth manifolds](../../../vector-bundles/covariant-derivatives-and-affine-connections/parallel-transport-and-lie-derivatives/cartan-magic-formula-on-manifolds.md)
- [Smooth vector fields](../../weinstein-conjecture/smooth-vector-field.md)
- [Exterior derivative of a one-form](../../weinstein-conjecture/is-exterior-derivative.md)
- [Maximal MFlow](../../../integral-curves/integral-curves-of-vector-fields/maximal-mflow.md)

## Proof depends on

- [Symplectic manifold and symplectomorphism](symplectic-manifold-and-symplectomorphism.md)
- [Cartan's magic formula on smooth manifolds](../../../vector-bundles/covariant-derivatives-and-affine-connections/parallel-transport-and-lie-derivatives/cartan-magic-formula-on-manifolds.md)
- [Exterior derivative of a one-form](../../weinstein-conjecture/is-exterior-derivative.md)
- [Maximal MFlow](../../../integral-curves/integral-curves-of-vector-fields/maximal-mflow.md)

## Sources

- D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford University Press, 2017, [doi:10.1093/oso/9780198794899.001.0001](https://doi.org/10.1093/oso/9780198794899.001.0001), §3.1–3.2 (Cartan's formula and isotopy differentiation).
- A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764, Springer, 2001, [doi:10.1007/978-3-540-45330-7](https://doi.org/10.1007/978-3-540-45330-7), §6.1–6.2 (Cartan's magic formula and Moser's differential equation).

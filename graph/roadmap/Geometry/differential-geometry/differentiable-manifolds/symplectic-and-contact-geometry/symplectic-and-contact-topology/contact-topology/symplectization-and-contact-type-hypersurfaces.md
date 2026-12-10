# Symplectization and contact-type hypersurfaces

The symplectization embeds any co-oriented contact manifold as a contact-type hypersurface inside an exact symplectic manifold carrying a radial Liouville vector field, turning contactomorphisms into homogeneous symplectomorphisms.

1. **Symplectization:** Let $(M, \alpha)$ be a smooth $(2n+1)$-dimensional manifold ($n \ge 1$) with contact form $\alpha$. The **symplectization** of $(M, \alpha)$ is the $(2n+2)$-dimensional manifold $SM = \mathbb R \times M$ (coordinate $t \in \mathbb R$) equipped with the exact $2$-form

    $$
    \omega = d(e^t \alpha) = e^t (dt \wedge \alpha + d\alpha).
    $$

    Because $\omega^{n+1} = (n+1) e^{(n+1)t}\,dt \wedge \alpha \wedge (d\alpha)^n$ is nowhere vanishing, $(SM, \omega)$ is an exact symplectic manifold with **Liouville vector field** $Z = \partial_t$ satisfying $\iota_Z \omega = e^t \alpha$ and $\mathcal L_Z \omega = \omega$. Any co-orientation-preserving contactomorphism $\varphi : (M_1, \alpha_1) \to (M_2, \alpha_2)$ with $\varphi^*\alpha_2 = e^g \alpha_1$ lifts to the exact symplectomorphism $\tilde\varphi(t, x) = (t - g(x), \varphi(x))$.

2. **Contact-type hypersurfaces:** A hypersurface $\Sigma \subset (W, \omega)$ in a $2n$-dimensional symplectic manifold is of **contact type** if there exists a Liouville vector field $Z$ defined on a neighborhood of $\Sigma$ (satisfying $\mathcal L_Z \omega = \omega$) that is everywhere transverse to $\Sigma$. Then $\alpha = (\iota_Z \omega)|_\Sigma$ is a contact form on $\Sigma$, and a neighborhood of $\Sigma$ in $(W, \omega)$ is symplectomorphic to $((-\varepsilon, \varepsilon) \times \Sigma, d(e^t \alpha))$.

## Depends on

- [Symplectic manifold and symplectomorphism](../linear-and-local-symplectic-geometry/symplectic-manifold-and-symplectomorphism.md)
- [Symplectic vector fields and Cartan's magic formula](../linear-and-local-symplectic-geometry/symplectic-vector-field-and-cartan-formula.md)
- [Contact manifolds, contact structures, and contactomorphisms](contact-manifold-and-contact-structure.md)
- [Existence, uniqueness, and invariance of the Reeb vector field](reeb-vector-field-existence-and-uniqueness.md)

## Proof depends on

- [Symplectic vector fields and Cartan's magic formula](../linear-and-local-symplectic-geometry/symplectic-vector-field-and-cartan-formula.md)
- [Contact manifolds, contact structures, and contactomorphisms](contact-manifold-and-contact-structure.md)

## Sources

- H. Geiges, *An Introduction to Contact Topology*, Cambridge Studies in Advanced Mathematics 109, Cambridge University Press, 2008, [doi:10.1017/CBO9780511611438](https://doi.org/10.1017/CBO9780511611438), §1.4 and §5.1 (Symplectization and contact-type hypersurfaces).
- D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford University Press, 2017, [doi:10.1093/oso/9780198794899.001.0001](https://doi.org/10.1093/oso/9780198794899.001.0001), §3.5 (Symplectization and contact-type boundaries).

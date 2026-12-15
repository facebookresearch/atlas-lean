# Gibbs measures for an absolutely summable interaction are quasilocal

Let $\Phi$ be an absolutely summable interaction potential on $\mathbb{Z}^d$ with single-spin space $E$, and let $\gamma^\Phi = (\gamma^\Phi_\Lambda)_{\Lambda \Subset \mathbb{Z}^d}$ be its Gibbs specification.

**Theorem (van Enter–Fernández–Sokal, Theorem 2.10, "the easy direction").** $\gamma^\Phi$ is *quasilocal*: for every finite $\Lambda \Subset \mathbb{Z}^d$ and every bounded measurable $f$ depending only on the spins in $\Lambda$, the finite-volume conditional expectation $\eta \mapsto \gamma^\Phi_\Lambda(f \mid \eta)$ is a continuous function of the boundary condition $\eta$, in the product topology on $E^{\mathbb{Z}^d \setminus \Lambda}$.

Consequently, every Gibbs measure for $\gamma^\Phi$ — every probability measure $\mu$ satisfying the DLR equations $\mu \gamma^\Phi_\Lambda = \mu$ for every finite $\Lambda$ — is quasilocal. Taking the contrapositive: a measure that is essentially discontinuous at some configuration (no version of its finite-volume conditional probabilities can be made continuous there by a modification on a null set) cannot be the Gibbs measure for any absolutely summable interaction.

This direction needs no hypothesis beyond absolute summability of $\Phi$; it is distinct from, and much easier than, the converse characterization (quasilocal and uniformly nonnull $\Rightarrow$ Gibbsian for some absolutely summable interaction), which is the nontrivial theorem of Kozlov and Sullivan (van Enter–Fernández–Sokal, Theorem 2.12) and is not needed on this page.

## Depends on

- [Gibbs specifications and the general DLR equation](../../ensembles-and-thermodynamic-limit/dobrushin-and-pirogov-sinai/gibbs-specification-and-dlr-equation.md): the interaction, specification and Gibbs-measure notions this statement uses

## Proof depends on

- [Gibbs specifications and the general DLR equation](../../ensembles-and-thermodynamic-limit/dobrushin-and-pirogov-sinai/gibbs-specification-and-dlr-equation.md): the finite-volume Hamiltonian and specification whose continuity in the boundary condition is proved

## Sources

- A. C. D. van Enter, R. Fernández, and A. D. Sokal, "Regularity properties and pathologies of position-space renormalization-group transformations: Scope and limitations of Gibbsian theory", *Journal of Statistical Physics* 72 (1993), 879–1167, Section 2.3.2, Theorem 2.10 and the surrounding discussion ("the proof that (a) ⇒ (b) is easy", Theorem 2.12), [doi:10.1007/BF01048183](https://doi.org/10.1007/BF01048183), also arXiv:hep-lat/9210032v1, §2.3.2–2.3.3, pp. 30–32.

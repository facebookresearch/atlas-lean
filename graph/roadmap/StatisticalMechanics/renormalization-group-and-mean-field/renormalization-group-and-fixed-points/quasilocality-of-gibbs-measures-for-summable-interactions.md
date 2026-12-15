# Gibbs measures for an absolutely summable interaction are quasilocal

Let $\Phi$ be an absolutely summable interaction potential on $\mathbb{Z}^d$ with a *finite* single-spin space $E$, and let $\gamma^\Phi = (\gamma^\Phi_\Lambda)_{\Lambda \Subset \mathbb{Z}^d}$ be its Gibbs specification.

**Theorem (quasilocality of absolutely summable Gibbs specifications; van Enter–Fernández–Sokal, Theorem 2.10; proved as Friedli–Velenik, Lemma 6.28).** $\gamma^\Phi$ is *quasilocal*: for every finite $\Lambda \Subset \mathbb{Z}^d$ and every bounded measurable $f$ depending only on the spins in $\Lambda$, the finite-volume conditional expectation $\eta \mapsto \gamma^\Phi_\Lambda(f \mid \eta)$ is a continuous function of the boundary condition $\eta$, in the product topology on $E^{\mathbb{Z}^d \setminus \Lambda}$.

For a finite single-spin space, this continuity condition coincides with the source's own (sup-norm) notion of quasilocality; for an infinite single-spin space the two notions can differ, which is why this page restricts to finite $E$ (the case this page's dependents need, e.g. the Ising model).

Consequently, every Gibbs measure for $\gamma^\Phi$ — every probability measure $\mu$ satisfying the DLR equations $\mu \gamma^\Phi_\Lambda = \mu$ for every finite $\Lambda$ — is quasilocal. Taking the contrapositive: for a finite single-spin space, a measure that is essentially discontinuous at some configuration (no version of its finite-volume conditional probabilities can be made continuous there by a modification on a null set) cannot be the Gibbs measure for any absolutely summable interaction.

This direction needs no hypothesis beyond absolute summability of $\Phi$; it is distinct from, and much easier than, the converse characterization (quasilocal and uniformly nonnull $\Rightarrow$ Gibbsian for some absolutely summable interaction), which is the nontrivial theorem of Kozlov alone (van Enter–Fernández–Sokal, Theorem 2.12, direction (b) $\Rightarrow$ (a)) and is not needed on this page.

## Depends on

- [Gibbs specifications and the general DLR equation](../../ensembles-and-thermodynamic-limit/dobrushin-and-pirogov-sinai/gibbs-specification-and-dlr-equation.md): the interaction, specification and Gibbs-measure notions this statement uses

## Proof depends on

- [Gibbs specifications and the general DLR equation](../../ensembles-and-thermodynamic-limit/dobrushin-and-pirogov-sinai/gibbs-specification-and-dlr-equation.md): the finite-volume Hamiltonian and specification whose continuity in the boundary condition is proved

## Remarks

The source's claims beyond the statement above:

- "Theorem 2.10. Let $\Phi$ be a uniformly convergent and $\gamma_0$-admissible interaction. [In particular this happens if $\Phi$ is absolutely summable, or if $\Phi$ is finite-range and $\gamma_0$-admissible.] Then the specification $\gamma_\Phi$ is quasilocal." (p. 31) — van Enter–Fernández–Sokal state this theorem but, per their own appendix, do not give a proof of it: "Theorem 2.10 and related results are discussed in [Georgii 1988, Section 2.2]" (p. 175).
- "The proof that (a) $\Rightarrow$ (b) is easy; the nontrivial proof that (b) $\Rightarrow$ (a) is due to Kozlov. The observation that (c) $\Rightarrow$ (b) for finite single-spin space was made by both Sullivan and Kozlov." (Theorem 2.12, p. 32) — the hard converse direction this page does not need is Kozlov's theorem alone; Sullivan's contribution is the separate, easier fact about finite single-spin space.

## Sources

- S. Friedli and Y. Velenik, *Statistical Mechanics of Lattice Systems*, Cambridge University Press, 2017, Chapter 6: Definition 6.25 (p. 265, quasilocality as continuity of the specification in the boundary condition) and Lemma 6.28 with its proof (p. 266, "If $\Phi$ is absolutely summable, then $\pi^\Phi$ is quasilocal"), [doi:10.1017/9781316882603](https://doi.org/10.1017/9781316882603). Friedli–Velenik's Chapter 6 treats a compact single-spin space, which includes the finite case this page uses.
- A. C. D. van Enter, R. Fernández, and A. D. Sokal, "Regularity properties and pathologies of position-space renormalization-group transformations: Scope and limitations of Gibbsian theory", *Journal of Statistical Physics* 72 (1993), 879–1167, Theorem 2.10 and Theorem 2.12 (the statement and attribution quoted in the Remarks above). Section, theorem and page numbers for this reference are the preprint's, arXiv:hep-lat/9210032v1, [doi:10.1007/BF01048183](https://doi.org/10.1007/BF01048183), Section 2.3.3 (p. 31) and Theorem 2.12 (p. 32); the finite-single-spin-space equivalence of continuity and quasilocality: end of Section 4.1.2 (p. 101).

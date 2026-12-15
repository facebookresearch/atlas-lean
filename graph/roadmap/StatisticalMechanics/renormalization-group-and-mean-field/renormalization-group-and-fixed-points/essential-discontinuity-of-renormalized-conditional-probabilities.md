# Essential discontinuity of the renormalized conditional probabilities

Let $J$ be such that $J' = \tfrac12\log\cosh 2J$ exceeds [the critical inverse temperature $\beta_c(2)$](../../gibbs-states-and-phase-transitions/phase-transition-of-the-ising-model/beta-c.md), let $\mu$ be any Gibbs measure for the ferromagnetic nearest-neighbor Ising model on $\mathbb{Z}^2$ at coupling $J$ and zero field, and let $\mu' = \mu \circ T_{\mathrm{dec}}^{-1}$ be its $b = 2$ decimated image. For an even integer $R$, let $\Lambda_R$ be the square of side $2R+1$ centered at the origin, let $\omega^{\mathrm{alt}}$ be the fully alternating image configuration, and let $A_{R,+}$ (resp. $A_{R,-}$) be the open set of image configurations that are alternating on the image sites of $\Lambda_R$, equal to $+1$ (resp. $-1$) on the image sites of the next layer $\Lambda_{R+2} \setminus \Lambda_R$, and arbitrary outside $\Lambda_{R+2}$.

**Claim (Steps 2–3).** There is $\delta > 0$, independent of $R$ (for $R$ sufficiently large) and of the configuration outside $\Lambda_{R+2}$, such that for every $\omega_1' \in A_{R,+}$ and $\omega_2' \in A_{R,-}$, the conditional expectations of the image spin at the origin under $\mu'$ (computed for one version of the conditional probabilities) satisfy

$$E_{\mu'}\bigl[\sigma'_{0,0} \mid \{\sigma'_{i} \}_{i \ne 0} = \omega_1'\bigr] - E_{\mu'}\bigl[\sigma'_{0,0} \mid \{\sigma'_i\}_{i \ne 0} = \omega_2'\bigr] \ge \delta.$$

Since every neighborhood of $\omega^{\mathrm{alt}}$ contains $A_{R,+} \cup A_{R,-}$ once $R$ is large enough, and both sets have strictly positive $\mu'$-measure, this means the conditional expectation of $\sigma'_{0,0}$ is *essentially discontinuous* at $\omega^{\mathrm{alt}}$: no modification on a set of $\mu'$-measure zero can make it continuous there.

The proof first uses Griffiths' second inequality for site-dependent couplings and fields (replacing the field $+2J$ at layer $\Lambda_{R+1}$ by $0$ and the field $+3J$ or $+J$ at layer $\Lambda_{R+2}$ by a uniform $+J$, a monotone comparison of Gibbs expectations under two sets of site-dependent fields on the same finite graph) to bound every internal spin's magnetization in $\Lambda_{R+1}$ uniformly below (resp. above) by a constant approaching the "+" (resp. "−") phase magnetization $M_0(J')$ of the decimated system, applied in particular at the internal spin $\sigma_{0,1}$ adjacent to the origin (giving a bound of the form $(1-\epsilon)(\tanh 2J)M_0(J')$). It then uses Griffiths' first inequality for site-dependent couplings and fields, applied to a power-series expansion in $J$ of the numerator difference $y - x = 2\langle \sinh 2J(\sigma_{0,1}+\sigma_{0,-1}+\sigma_{1,0}+\sigma_{-1,0})\rangle_+$ arising when "unfixing" the image spin at the origin, to pass from that internal-spin bound to the stated bound (4.14).

## Depends on

- [Conditioning on the alternating configuration reduces the modified object system to an ordinary zero-field Ising model](alternating-configuration-decouples-into-decorated-ising.md): the decimated measure $\mu'$ and the modified object system this page's bound is about
- [Phase coexistence of the modified object system at the alternating configuration](phase-coexistence-of-the-modified-object-system.md): the two phases of the decimated system this page's bound compares
- [Critical inverse temperature from spontaneous magnetization](../../gibbs-states-and-phase-transitions/phase-transition-of-the-ising-model/beta-c.md): the critical inverse temperature $\beta_c(2)$ this page's hypothesis is phrased with

## Proof depends on

- [Conditioning on the alternating configuration reduces the modified object system to an ordinary zero-field Ising model](alternating-configuration-decouples-into-decorated-ising.md): the decorated-lattice identification of the modified object system that the layer-field bounds are stated on
- [Phase coexistence of the modified object system at the alternating configuration](phase-coexistence-of-the-modified-object-system.md): the "+" and "−" phases supplying the uniform lower and upper bounds
- [Existence of the Ising phase transition](../../gibbs-states-and-phase-transitions/phase-transition-of-the-ising-model/ising-phase-transition-of-two-le.md): the positive spontaneous magnetization $M_0(J') > 0$ the bound needs
- [Griffiths' second inequality for inhomogeneous couplings](../../correlation-inequalities/griffiths-inequalities/gks-second-j.md): the site-dependent-field comparison used to replace the layer fields
- [Griffiths' first inequality for inhomogeneous couplings](../../correlation-inequalities/griffiths-inequalities/gks-first-j.md): nonnegativity of the odd-order terms in the power-series expansion used to "unfix" the origin

## Remarks

The source's claims beyond the statement above:

- "we have proven that for all $\omega_1' \in A_{R,+}$ and $\omega_2' \in A_{R,-}$… the conditional expectations of $\sigma'_{0,0}$ are discontinuous as a function of the boundary conditions" (p. 100, the Conclusion-of-the-argument paragraph), stated here as the quantitative bound (4.14).

## Sources

- A. C. D. van Enter, R. Fernández, and A. D. Sokal, "Regularity properties and pathologies of position-space renormalization-group transformations: Scope and limitations of Gibbsian theory", *Journal of Statistical Physics* 72 (1993), 879–1167. Section, theorem and page numbers below are the preprint's, arXiv:hep-lat/9210032v1, [doi:10.1007/BF01048183](https://doi.org/10.1007/BF01048183). Section 4.1.2, Step 2 (pp. 96–99, the effective-field bounds and eq. (4.6) on p. 97, Figure 4 on p. 98) and Step 3 (p. 100, "unfixing" the spin at the origin, eqs. (4.7)–(4.13)); the bound (4.14) itself is in the "Conclusion of the argument" paragraph, p. 101.

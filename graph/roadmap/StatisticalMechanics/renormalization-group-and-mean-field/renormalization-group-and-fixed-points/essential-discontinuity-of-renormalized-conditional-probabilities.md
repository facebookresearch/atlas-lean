# Essential discontinuity of the renormalized conditional probabilities

Let $J > \tfrac12\cosh^{-1}(1+\sqrt2)$, let $\mu$ be any Gibbs measure for the ferromagnetic nearest-neighbor Ising model on $\mathbb{Z}^2$ at coupling $J$ and zero field, and let $\mu' = \mu \circ T_{\mathrm{dec}}^{-1}$ be its $b = 2$ decimated image. For an even integer $R$, let $\Lambda_R$ be the square of side $2R+1$ centered at the origin, let $\omega^{\mathrm{alt}}$ be the fully alternating image configuration, and let $A_{R,+}$ (resp. $A_{R,-}$) be the open set of image configurations that are alternating on the image sites of $\Lambda_R$, equal to $+1$ (resp. $-1$) on the image sites of the next layer $\Lambda_{R+2} \setminus \Lambda_R$, and arbitrary outside $\Lambda_{R+2}$.

**Claim (Steps 2–3).** There is $\delta > 0$, independent of $R$ (for $R$ sufficiently large) and of the configuration outside $\Lambda_{R+2}$, such that for every $\omega_1' \in A_{R,+}$ and $\omega_2' \in A_{R,-}$, the conditional expectations of the image spin at the origin under $\mu'$ (computed for one version of the conditional probabilities) satisfy

$$E_{\mu'}\bigl[\sigma'_{0,0} \mid \{\sigma'_{i} \}_{i \ne 0} = \omega_1'\bigr] - E_{\mu'}\bigl[\sigma'_{0,0} \mid \{\sigma'_i\}_{i \ne 0} = \omega_2'\bigr] \ge \delta.$$

Since $A_{R,+} \cup A_{R,-}$, for $R$ large, is contained in every neighborhood of $\omega^{\mathrm{alt}}$ and both sets have strictly positive $\mu'$-measure, this means the conditional expectation of $\sigma'_{0,0}$ is *essentially discontinuous* at $\omega^{\mathrm{alt}}$: no modification on a set of $\mu'$-measure zero can make it continuous there.

The proof uses, on top of [phase coexistence of the modified object system](phase-coexistence-of-the-modified-object-system.md): the FKG inequality (or equivalently the second Griffiths inequality) to replace the fields on layer $\Lambda_{R+1}$ by zero and those on layer $\Lambda_{R+2}$ by a uniform field, obtaining a lower (resp. upper) bound on the internal-spin magnetizations in terms of the "+" (resp. "−") phase of the decimated system at coupling $J'$; and the first Griffiths inequality, applied to a power-series expansion in $J$, to pass from a bound on internal-spin magnetizations near the layer to the stated bound on the conditional expectation at the origin itself.

## Depends on

- [Phase coexistence of the modified object system at the alternating configuration](phase-coexistence-of-the-modified-object-system.md): the two phases of the decimated system this page's bound compares

## Proof depends on

- [Phase coexistence of the modified object system at the alternating configuration](phase-coexistence-of-the-modified-object-system.md): the "+" and "−" phases supplying the uniform lower and upper bounds
- [FKG inequality](../../correlation-inequalities/ifk-ising-prob-positively-associated.md): monotonicity used to replace the layer fields by the comparison fields
- [Second Griffiths inequality (GKS II)](../../correlation-inequalities/griffiths-inequalities/gks-second.md): the alternative route to the same monotonicity, used interchangeably with FKG in the source
- [First Griffiths inequality (GKS I)](../../correlation-inequalities/griffiths-inequalities/gks-first.md): nonnegativity of the odd-order terms in the power-series expansion used to "unfix" the origin

## Sources

- A. C. D. van Enter, R. Fernández, and A. D. Sokal, "Regularity properties and pathologies of position-space renormalization-group transformations: Scope and limitations of Gibbsian theory", *Journal of Statistical Physics* 72 (1993), 879–1167, Section 4.1.2, Step 2 (pp. 95–98, the effective-field bounds of Figure 4, eq. (4.6)) and Step 3 (pp. 99–100, "unfixing" the spin at the origin, eqs. (4.7)–(4.14)), [doi:10.1007/BF01048183](https://doi.org/10.1007/BF01048183), also arXiv:hep-lat/9210032v1, §4.1.2, pp. 95–100.

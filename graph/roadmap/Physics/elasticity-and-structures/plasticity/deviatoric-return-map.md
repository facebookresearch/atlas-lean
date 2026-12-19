# Deviatoric return map

Stresses and strains are real $3 \times 3$ matrices with the Frobenius inner product $\langle A, B\rangle = \sum_{i,j} A_{ij} B_{ij}$. For a stress $\sigma$ let $p(\sigma) = \operatorname{tr}\sigma / 3$ be its [mean stress](../linear-elastostatics/cauchy-stress-small-strain-and-mohr-s-circle/mean-stress.md) and $\operatorname{dev}\sigma = \sigma - p(\sigma) I$ its [deviator](../linear-elastostatics/cauchy-stress-small-strain-and-mohr-s-circle/deviatoric-stress.md), where $I$ is the $3\times3$ identity matrix, and let $\mathcal{D}$ be the set of [symmetric trace-free stresses](deviatoric-return-map-in-the-frobenius-metric/deviatoric-stresses.md). Let $\mu > 0$ be the shear modulus, let the yield section $K \subseteq \mathcal{D}$ be nonempty, convex and complete in the Frobenius metric, and let $\sigma_{\mathrm{tr}}$ be a [symmetric trial stress](../linear-elastostatics/cauchy-stress-small-strain-and-mohr-s-circle/is-symmetric-stress.md). Put

$$
s = P_K(\operatorname{dev}\sigma_{\mathrm{tr}}), \qquad \sigma = p(\sigma_{\mathrm{tr}})\, I + s, \qquad \Delta\varepsilon_p = \frac{\sigma_{\mathrm{tr}} - \sigma}{2\mu},
$$

where $P_K$ is the [nearest-point projection](../../../Analysis/hilbert-spaces/hilbert-projection-theorem/convex-projection.md) onto $K$ and $\Delta\varepsilon_p$ is the [plastic strain increment](deviatoric-return-map-in-the-frobenius-metric/plastic-strain-increment.md). Then:

- $\operatorname{dev}\sigma_{\mathrm{tr}} \in \mathcal{D}$ and $s \in K$;
- $\sigma$ is symmetric, with mean stress $p(\sigma) = p(\sigma_{\mathrm{tr}})$ and deviator $\operatorname{dev}\sigma = s$;
- $\Delta\varepsilon_p = (\operatorname{dev}\sigma_{\mathrm{tr}} - s)/(2\mu)$, and $\Delta\varepsilon_p \in \mathcal{D}$ (no volumetric plastic strain);
- $\sigma = \sigma_{\mathrm{tr}} - 2\mu\,\Delta\varepsilon_p$;
- if $\operatorname{dev}\sigma_{\mathrm{tr}} \in K$, then $\Delta\varepsilon_p = 0$ and $\sigma = \sigma_{\mathrm{tr}}$.

## Sources

- J. C. Simo and T. J. R. Hughes, *Computational Inelasticity*, Springer, 1998, Chapters 2–3 (return mapping).

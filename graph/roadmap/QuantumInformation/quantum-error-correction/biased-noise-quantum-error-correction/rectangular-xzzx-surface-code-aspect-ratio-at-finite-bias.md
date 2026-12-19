# Rectangular unrotated $XZZX$ surface code aspect ratio at finite bias

For an open rectangular $XZZX$ surface-code patch oriented so that dominant Pauli-$Z$ error strings run exclusively along one lattice axis, balancing leading-order low-rate logical $Z$ and $X$ failure estimates gives aspect ratio $d_Z / d_X \approx 1 - \log\eta / \log p$.

Consider an open rectangular $XZZX$ surface-code patch whose boundary orientation aligns dominant Pauli-$Z$ error chains along a single axis (Bonilla Ataides et al. 2021, Fig. 1h, referred to there as a rectangular patch on the rotated lattice geometry). Let $d_Z$ and $d_X$ denote the minimum weights of purely-$Z$ and purely-$X$ nontrivial logical operators, respectively. Under biased Pauli noise with high-rate probability $p_{\mathrm{hr}} \sim p$ and low-rate probability $p_{\mathrm{lr}} \sim p / \eta$, dropping entropic multiplicities in the low-rate regime approximates the logical failure probabilities along the two directions by $P_{\mathrm{hr}} \sim p^{d_Z / 2}$ and $P_{\mathrm{lr}} \sim (p / \eta)^{d_X / 2}$. Equating these leading exponents yields the target aspect ratio

$$
\frac{d_Z}{d_X} \approx 1 - \frac{\log \eta}{\log p}
$$

(Bonilla Ataides et al. 2021, Results, Eq. (4)). At $p \sim 1\%$ and $\eta \sim 100$, this relation gives $d_X \sim d_Z / 2$; more generally, tailoring the rectangular dimensions shortens the low-rate side by a factor $O(1 / \log \eta)$.

## Depends on

- [Exact $50\%$ pure-dephasing threshold of the $XZZX$ surface code](xzzx-surface-code-fifty-percent-pure-dephasing-threshold.md)
- [Planar surface code parameters](../topological-codes/planar-surface-code-parameters.md)

## Proof depends on

- [One-dimensional decoupling of the $XZZX$ surface code under pure dephasing](xzzx-surface-code-one-dimensional-decoupling-under-pure-dephasing.md)
- [Threshold for minimum-weight decoding of the toric code](../topological-codes/threshold-for-minimum-weight-decoding-of-the-toric-code.md)

## Sources

- J. P. Bonilla Ataides, D. K. Tuckett, S. D. Bartlett, S. T. Flammia and B. J. Brown, *The XZZX surface code*, Nat. Commun. 12 (2021), 2172 (`arXiv:2009.07851v3`), Results, Eq. (4) and Fig. 1h. [https://doi.org/10.1038/s41467-021-22274-1](https://doi.org/10.1038/s41467-021-22274-1), [https://arxiv.org/abs/2009.07851v3](https://arxiv.org/abs/2009.07851v3)

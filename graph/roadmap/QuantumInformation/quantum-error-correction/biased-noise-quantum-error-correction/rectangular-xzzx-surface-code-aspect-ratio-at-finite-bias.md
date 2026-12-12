# Rectangular unrotated $XZZX$ surface code aspect ratio at finite bias

For the $XZZX$ surface code with rectangular boundaries on the lattice orientation in which high-rate Pauli-$Z$ error strings align along one direction only (which Bonilla Ataides et al. call a rectangle on a rotated lattice geometry), equating leading-order $Z$ and $X$ failure rates yields $d_Z / d_X \approx 1 - \log\eta / \log p$.

For the $XZZX$ surface code with rectangular boundaries on the lattice orientation in which high-rate Pauli-$Z$ error strings align along one direction only (Bonilla Ataides et al. 2021, Fig. 1h; the orientation the source calls a rectangle "on a rotated lattice geometry"), let $d_X$ ($d_Z$) be the least weight of a logical operator made of only Pauli-$X$ (Pauli-$Z$) operators. Assuming high-rate errors at rate $p_{h.r.} \sim p$ and low-rate errors at rate $p_{l.r.} \sim p / \eta$, and approximating the logical failure rates by $P_{h.r.} \sim p^{d_Z / 2}$ and $P_{l.r.} \sim (p / \eta)^{d_X / 2}$ (entropy terms neglected, low error rates), equating them gives

$$
\frac{d_Z}{d_X} \approx 1 - \frac{\log \eta}{\log p}
$$

(Bonilla Ataides et al. 2021, Results, Eq. (4)); for $p \sim 1\%$ and $\eta \sim 100$ this gives $d_X \sim d_Z / 2$. With this geometry one side of the lattice can be reduced by a factor $O(1 / \log \eta)$.

## Depends on

- [Exact $50\%$ pure-dephasing threshold of the $XZZX$ surface code](xzzx-surface-code-fifty-percent-pure-dephasing-threshold.md)
- [Planar surface code parameters](../topological-codes/planar-surface-code-parameters.md)

## Proof depends on

- [One-dimensional decoupling of the $XZZX$ surface code under pure dephasing](xzzx-surface-code-one-dimensional-decoupling-under-pure-dephasing.md)
- [Threshold for minimum-weight decoding of the toric code](../topological-codes/threshold-for-minimum-weight-decoding-of-the-toric-code.md)

## Sources

- J. P. Bonilla Ataides, D. K. Tuckett, S. D. Bartlett, S. T. Flammia and B. J. Brown, *The XZZX surface code*, Nat. Commun. 12 (2021), 2172, Results, Eq. (4) and Fig. 1h. [https://doi.org/10.1038/s41467-021-22274-1](https://doi.org/10.1038/s41467-021-22274-1)

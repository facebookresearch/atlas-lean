# Holevo–Schumacher–Westmoreland (HSW) classical capacity theorem

The classical capacity $C(\Phi)$ of any finite-dimensional quantum channel $\Phi$ equals its regularized Holevo capacity: $C(\Phi) = \lim_{n \to \infty} \frac{1}{n}\chi(\Phi^{\otimes n})$, achieved by random coding with codewords that are products across blocks of channel uses, allowing entanglement within each block, with joint typicality decoding, and upper-bounded by Holevo's theorem.

Let $\Phi : \mathcal{L}(\mathcal{H}_A) \to \mathcal{L}(\mathcal{H}_B)$ be a quantum channel between finite-dimensional complex Hilbert spaces of positive dimensions, and let $C(\Phi)$ be its operational classical capacity (the supremum of rates $R \ge 0$ achievable with vanishing maximal error probability over $n$-use block codes as $n \to \infty$).

(Holevo 1998; Schumacher–Westmoreland 1997; Watrous 2018, Theorem 8.27; Wilde 2017, Theorem 20.3.1)

$$
C(\Phi) = \chi_{\mathrm{reg}}(\Phi) = \lim_{n \to \infty} \frac{1}{n}\,\chi\bigl(\Phi^{\otimes n}\bigr).
$$

In particular, every rate $R < \chi(\Phi)$ is achievable using only product-state codewords across channel uses, and blocking over $k$ channel uses achieves every rate $R < \frac{1}{k}\chi(\Phi^{\otimes k})$; conversely, no rate strictly exceeding $\chi_{\mathrm{reg}}(\Phi)$ is achievable even with arbitrary entangled input states and joint measurements.

## Expansion

This is a landmark asymptotic coding theorem; its proof decomposes into the following planned leaves:

- **Single-letter HSW direct coding (product-state achievability):** Fix an input ensemble $\{(p_x, \rho_x)\}$ with $\sigma_x = \Phi(\rho_x)$ and $\bar{\sigma} = \sum_x p_x \sigma_x$. Combine the $\delta$-typical projector $\Pi_\delta^n$ for $\bar{\sigma}^{\otimes n}$ (rank $\le 2^{n(S(\bar{\sigma})+\delta)}$) and conditionally typical projectors $\Pi_{\delta, x^n}^n$ for $\sigma_{x^n}$ (rank $\le 2^{n(\sum_x p_x S(\sigma_x)+\delta)}$) inside the quantum packing lemma to show average decoding error vanishes whenever $R < \chi(\{p_x, \sigma_x\}) - 2\delta$.
- **Expurgation from average to maximal error:** Discard the worst half of the random codebook (losing only $1/n$ bit per channel use in rate) to convert vanishing average error into vanishing maximal error probability.
- **Blocking and converse assembly:** Apply single-letter achievability to $\Phi^{\otimes k}$ for each $k \ge 1$ to achieve $\sup_k \frac{1}{k}\chi(\Phi^{\otimes k}) = \chi_{\mathrm{reg}}(\Phi)$, and combine with Holevo's theorem and Fano's inequality to obtain the matching converse $C(\Phi) \le \chi_{\mathrm{reg}}(\Phi)$.

## Depends on

- [Holevo capacity and regularized classical capacity of a quantum channel](holevo-capacity-and-regularized-classical-capacity.md)
- [Operational classical and quantum capacities](../remaining-clauses-of-operational-capacity-definitions.md)

## Proof depends on

- [Gentle operator lemma and quantum packing lemma](gentle-operator-lemma-and-packing-lemma.md)
- [Typical subspace](../typical-subspace.md)
- [Holevo's theorem](../holevo-s-theorem.md)
- [Converse bounds for the capacities of a quantum channel](../../quantum-operations/converse-bounds-for-the-capacities-of-a-quantum-channel.md)

## Sources

- A. S. Holevo, *The capacity of the quantum channel with general signal states*, IEEE Trans. Inform. Theory 44 (1998), 269–273, Theorem. <https://doi.org/10.1109/18.651037>
- B. Schumacher and M. D. Westmoreland, *Sending classical information via noisy quantum channels*, Phys. Rev. A 56 (1997), 131–138, Section III. <https://doi.org/10.1103/PhysRevA.56.131>
- J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018 (author copy), Theorem 8.27. <https://cs.uwaterloo.ca/~watrous/TQI/TQI.pdf>
- M. M. Wilde, *Quantum Information Theory* (2nd ed.), Cambridge University Press, 2017, Theorem 20.3.1. <https://doi.org/10.1017/9781316809976>

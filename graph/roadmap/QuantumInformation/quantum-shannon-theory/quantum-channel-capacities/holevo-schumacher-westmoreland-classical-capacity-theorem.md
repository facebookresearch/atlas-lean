# Holevo–Schumacher–Westmoreland (HSW) classical capacity theorem

The classical capacity $C(\Phi)$ of any finite-dimensional quantum channel $\Phi$ equals its regularized Holevo capacity: $C(\Phi) = \lim_{n \to \infty} \frac{1}{n}\chi(\Phi^{\otimes n})$, achieved by random coding with codewords that are products across blocks of channel uses, allowing entanglement within each block, with joint typicality decoding, and upper-bounded by Holevo's theorem.

Let $\Phi : \mathcal{L}(\mathcal{H}_A) \to \mathcal{L}(\mathcal{H}_B)$ be a quantum channel between finite-dimensional complex Hilbert spaces of positive dimensions, and let $C(\Phi)$ be its operational classical capacity (the supremum of rates $R \ge 0$ achievable with vanishing maximal error probability over $n$-use block codes as $n \to \infty$).

(Holevo 1998; Schumacher–Westmoreland 1997; Watrous 2018, Theorem 8.27; Wilde 2017, Theorem 20.3.1)

$$
C(\Phi) = \chi_{\mathrm{reg}}(\Phi) = \lim_{n \to \infty} \frac{1}{n}\,\chi\bigl(\Phi^{\otimes n}\bigr).
$$

In particular, every rate $R < \chi(\Phi)$ is achievable using only product-state codewords across channel uses, and blocking over $k$ channel uses achieves every rate $R < \frac{1}{k}\chi(\Phi^{\otimes k})$; conversely, no rate strictly exceeding $\chi_{\mathrm{reg}}(\Phi)$ is achievable even with arbitrary entangled input states and joint measurements.

## Expansion

- **Single-letter HSW direct coding.** For a finite input ensemble with output states $\sigma_x=\Phi(\rho_x)$ and average $\bar\sigma=\sum_x p_x\sigma_x$, square-root normalization supplies the decoding measurement once the typical projectors are chosen. Use the average-state typical-projector rank bound $2^{n(S(\bar\sigma)+\delta)}$ and its spectral bound on the projected average state. Establish the conditional-projector rank estimate in expectation over words drawn independently from $p$, with bound $2^{n(\sum_x p_xS(\sigma_x)+\delta)}$, and the high-probability acceptance estimates for the two projectors. Combine these estimates in the random-coding packing argument to show vanishing average decoding error at rates below the output ensemble's Holevo information minus $2\delta$.
- **Expurgation.** The expurgation lemma converts a fixed code with average error less than $\delta/2$ into a code with maximal error less than $\delta$ and half as many messages. At block length $n$, this costs exactly $1/n$ bit per channel use.
- **Blocking and converse assembly.** Apply single-letter achievability to $\Phi^{\otimes k}$ for each $k\ge 1$, divide rates by $k$ to count bits per original channel use, and justify that the supremum of the normalized Holevo capacities equals the regularized limit. For the converse, apply Holevo's theorem to the output ensemble of a uniform message encoded by arbitrary input states and decoded by a joint measurement. The uniform-message mutual-information bound gives the matching lower estimate in terms of the message length and maximal decoding error. Divide the resulting Holevo bound by the block length and pass to the vanishing-error limit to obtain $C(\Phi)\le\chi_{\mathrm{reg}}(\Phi)$.

## Depends on

- [Holevo capacity and regularized classical capacity of a quantum channel](holevo-capacity-and-regularized-classical-capacity.md)
- [Operational classical and quantum capacities](../remaining-clauses-of-operational-capacity-definitions.md)

## Proof depends on


- [Gentle operator lemma and quantum packing lemma](gentle-operator-lemma-and-packing-lemma.md)
- [Typical subspace](../typical-subspace.md)
- [Holevo's theorem](../holevo-s-theorem.md)
- [Converse bounds for the capacities of a quantum channel](../../quantum-operations/converse-bounds-for-the-capacities-of-a-quantum-channel.md)
- [Normalization of the square-root decoding measurement](square-root-decoder-normalization.md)
- [Expurgation of half the messages in a binary code](binary-code-expurgation.md)
- [Mutual-information lower bound for decoding a uniform message](uniform-message-information-bound.md)

## Sources

- A. S. Holevo, *The capacity of the quantum channel with general signal states*, IEEE Trans. Inform. Theory 44 (1998), 269–273, Theorem. <https://doi.org/10.1109/18.651037>
- B. Schumacher and M. D. Westmoreland, *Sending classical information via noisy quantum channels*, Phys. Rev. A 56 (1997), 131–138, Section III. <https://doi.org/10.1103/PhysRevA.56.131>
- J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018 (author copy), Theorem 8.27. <https://cs.uwaterloo.ca/~watrous/TQI/TQI.pdf>
- M. M. Wilde, *Quantum Information Theory* (2nd ed.), Cambridge University Press, 2017, Theorem 20.3.1. <https://doi.org/10.1017/9781316809976>

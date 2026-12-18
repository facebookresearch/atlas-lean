# Ahlswede–Gács–Körner blowing-up lemma

Blowing up a set of not exponentially small probability under a product measure by a sublinear Hamming radius yields a set of probability close to one; this powers strong converses in multi-user information theory.

**Theorem (Ahlswede–Gács–Körner, 1976).** Let $\mathcal{X}$ be finite, $P = P_1 \otimes \cdots \otimes P_n$ a product measure on $\mathcal{X}^n$, and for $A \subseteq \mathcal{X}^n$ and $\ell \ge 0$ let $\Gamma^{\ell}A$ be the set of sequences within Hamming distance $\ell$ of $A$. Then for every $\ell \ge \sqrt{\tfrac{n}{2}\ln\frac{1}{P(A)}}$,

$$
P(\Gamma^{\ell} A) \ge 1 - \exp\Biggl(-\frac{2}{n}\Bigl(\ell - \sqrt{\tfrac{n}{2}\ln\tfrac{1}{P(A)}}\Bigr)^2\Biggr).
$$

In particular, if $\varepsilon_n \to 0$ and $P(A_n) \ge e^{-n\varepsilon_n}$, then there are $\ell_n = o(n)$ with $P(\Gamma^{\ell_n} A_n) \to 1$.

## Expansion

Marton's proof: apply the transportation inequality to $Q = P(\cdot \mid A)$ and to $Q' = P(\cdot \mid (\Gamma^\ell A)^c)$; any coupling of $Q$ with $Q'$ moves points at least $\ell$ in Hamming distance, so the triangle inequality for $\bar d$ gives $\ell/n \le \sqrt{\ln(1/P(A))/(2n)} + \sqrt{\ln(1/P((\Gamma^\ell A)^c))/(2n)}$, which rearranges to the bound. The original proof used a combinatorial argument for product measures.

Key unstated prerequisites needed before this node is ready for formalization:

- Hamming neighborhoods and the transportation inequality for product measures.
- Triangle inequality for the $\bar d$ distance.

## Depends on

- [Marton transportation-cost inequality](marton-transportation-cost-inequality.md)

## Proof depends on

- [Marton transportation-cost inequality](marton-transportation-cost-inequality.md)
- [Tensorization of KL divergence and product Pinsker bounds](kl-tensorization-for-products.md)
- [Pinsker's inequality, square-root form](../total-variation-and-pinsker-s-inequality/total-variation-dist-le-sqrt-kl-div.md)

## Sources

- R. Ahlswede, P. Gács and J. Körner, "Bounds on conditional probabilities with applications in multi-user communication", *Zeitschrift für Wahrscheinlichkeitstheorie und verwandte Gebiete* 34(2) (1976), 157–177, [doi:10.1007/BF00535682](https://doi.org/10.1007/BF00535682) (blowing-up lemma).
- K. Marton, "A simple proof of the blowing-up lemma", *IEEE Transactions on Information Theory* 32(3) (1986), 445–446, [doi:10.1109/TIT.1986.1057176](https://doi.org/10.1109/TIT.1986.1057176) (quantitative form stated above).

# Formulas coding Buszkowski rules

Let $\mathcal R$ be a finite set of [Buszkowski rules](buszkowski-rule-extensions.md). The set $\mathcal G_{\mathcal R}$ consists of the formula $(r/q)/p$ for each rule $(B_1)$ with premises $\Pi_1 \to p$, $\Pi_2 \to q$ and conclusion $\Pi_1,\Pi_2 \to r$, and the formula $r/(p/q)$ for each rule $(B_2)$ with premise $\Pi,q \to p$ and conclusion $\Pi \to r$.

For a finite set $\mathcal B=\{B_1,\ldots,B_n\}$ of formulas, write ${!}\Gamma_{\mathcal B}$ for the antecedent sequence ${!}B_1,\ldots,{!}B_n$ in an enumeration without repetition. In [${!}\mathbf{L}^*$](../lambek-calculus-with-a-relevant-modality.md) the order of this prefix does not affect derivability, by its permutation rules.

## Depends on

- [Lambek calculi extended by Buszkowski rules](buszkowski-rule-extensions.md)
- [Lambek calculus with a relevant modality](../lambek-calculus-with-a-relevant-modality.md)

## Proof depends on

None.

## Sources

- M. Kanovich, S. Kuznetsov and A. Scedrov, "Undecidability of the Lambek calculus with a relevant modality", *Formal Grammar 2015/2016*, LNCS 9804, 240–256, 2016, [doi:10.1007/978-3-662-53042-9_14](https://doi.org/10.1007/978-3-662-53042-9_14). Authors' copy [arXiv:1601.06303v4](https://arxiv.org/abs/1601.06303v4), §4, p. 10, definitions immediately preceding Theorem 5.

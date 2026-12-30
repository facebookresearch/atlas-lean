# Internalizing Buszkowski rules with a relevant modality

**Theorem (Kanovich, Kuznetsov and Scedrov).** Fix a finite set $\mathcal R$ of [Buszkowski rules](buszkowski-rule-extensions.md) and a sequent $\Pi\to A$ of $\mathbf{L}^*$. In the notation of the [rule codes](buszkowski-rule-codes.md),

$$
\mathbf{L}^*+\mathcal R \vdash \Pi\to A
\quad\Longleftrightarrow\quad
\exists\,\mathcal B\subseteq \mathcal G_{\mathcal R},\quad
{!}\mathbf{L}^* \vdash {!}\Gamma_{\mathcal B},\Pi\to A.
$$

The right-division case used in §4 has $\Pi\to A$ in the $/$-only language, and uses $\mathbf{L}^*_{/}+\mathcal R$ and ${!}\mathbf{L}^*_{/}$. The subset may depend on the sequent; it cannot in general be replaced by all of $\mathcal G_{\mathcal R}$, since the modality does not permit weakening.

## Depends on

- [Lambek calculi extended by Buszkowski rules](buszkowski-rule-extensions.md)
- [Formulas coding Buszkowski rules](buszkowski-rule-codes.md)
- [Lambek calculus with a relevant modality](../lambek-calculus-with-a-relevant-modality.md)

## Proof depends on

- [Cut is admissible for Buszkowski rule extensions](cut-admissibility.md)
- [Marked-code simulation of the first Buszkowski rule](simulate-first-buszkowski-rule.md)
- [Marked-code simulation of the second Buszkowski rule](simulate-second-buszkowski-rule.md)
- [Right-division calculus with a set of marked antecedent formulas](right-division-marked-set-calculus.md)
- [Normal form for right-division derivations with marked rule codes](normalize-marked-rule-code-derivations.md)
- [Decoding normalized marked derivations into Buszkowski rule extensions](decode-normalized-marked-derivations.md)

## Expansion

In the right-division case the forward direction combines the two marked-code simulations, and the converse passes from ${!}\mathbf L^*_{/}$ to the set-based calculus, normalizes the derivation and decodes it by admissible cuts into a derivation in $\mathbf{L}^*+\mathcal R$. To state that case with $\mathbf{L}^*_{/}+\mathcal R$, add a page showing that a sequent of the $/$-only language derivable in $\mathbf{L}^*+\mathcal R$ is derivable in $\mathbf{L}^*_{/}+\mathcal R$. For sequents containing left division, account for both left-division rules in the forward simulation, extend the set-based calculus, its normalization and the cut-based decoding to those rules, and handle them in the converse induction.

## Sources

- M. Kanovich, S. Kuznetsov and A. Scedrov, "Undecidability of the Lambek calculus with a relevant modality", *Formal Grammar 2015/2016*, LNCS 9804, 240–256, 2016, [doi:10.1007/978-3-662-53042-9_14](https://doi.org/10.1007/978-3-662-53042-9_14). Authors' copy [arXiv:1601.06303v4](https://arxiv.org/abs/1601.06303v4), §4, Theorem 5 and ensuing example, p. 11; proof, pp. 11–13; right-division restrictions in the converse, p. 12, and in the proof of Theorem 1, p. 13.

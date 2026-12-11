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

## Expansion

The proof simulates the two rule forms with the marked right-division codes. For the converse, add a prerequisite for the source's normalization of right-division derivations with a set of marked formulas in the antecedent: the left modality rule is put next to the right-division left rule with the same active formula, giving the two code cases on pp. 12–13. The general two-division statement also needs the proof prerequisites for sequents containing left division.

## Sources

- M. Kanovich, S. Kuznetsov and A. Scedrov, "Undecidability of the Lambek calculus with a relevant modality", *Formal Grammar 2015/2016*, LNCS 9804, 240–256, 2016, [doi:10.1007/978-3-662-53042-9_14](https://doi.org/10.1007/978-3-662-53042-9_14). Authors' copy [arXiv:1601.06303v4](https://arxiv.org/abs/1601.06303v4), §4, Theorem 5 and ensuing example, p. 11; proof, pp. 11–13; right-division restrictions in the converse, p. 12, and in the proof of Theorem 1, p. 13.

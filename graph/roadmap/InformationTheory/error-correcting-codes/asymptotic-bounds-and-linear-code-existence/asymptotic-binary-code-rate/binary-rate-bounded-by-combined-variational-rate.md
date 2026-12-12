# Binary code rate bounded by the combined variational rate, as a statement

This is the statement that for every real $0<\delta<1/2$, $R(\delta)\le V(\delta)$, where $V$ is the minimum of the Hamming and Johnson variational infima. It has been claimed in OpenAI's *Ten Advances in Mathematics and Theoretical Computer Science*, Chapter 2, as the first inequality of Theorem 1.1, $R_2(\delta)\le\kappa_{\rm bin}(\delta)$ with $\kappa_{\rm bin}=\min\{\kappa_{\rm H},\kappa_{\rm CW}\}$ (p. 30; version of 6 August 2026); the form stated here, with the constant-weight infimum called Johnson's, is a claimed statement of OpenAI's `openai/ten-proofs` formal development (revision `94bc0feb`), `binaryRate_le_combinedVariationalRate`. The source is a preprint; no published version is listed.

Coregliano, Jeronimo and Jones describe determining the best asymptotic rate $R_2(\delta)$ of binary codes as "a longstanding open problem in coding theory" and state, of the Gilbert–Varshamov and McEliece–Rodemich–Rumsey–Welch bounds, "To date these results remain the best known lower and upper bounds on $R_2(\delta)$" (ITCS 2022, abstract).

## Depends on

- [Asymptotic binary code rate and the classical first bound](asymptotic-binary-code-rate.md)
- [Hamming and Johnson variational rates](hamming-and-johnson-variational-rates.md)

## Sources

- OpenAI, [*Ten Advances in Mathematics and Theoretical Computer Science*](https://cdn.openai.com/pdf/ten-proofs-oai.pdf), Chapter 2 (version of 6 August 2026; a preprint): Theorem 1.1, p. 30.
- L. N. Coregliano, F. G. Jeronimo and C. Jones, ["A complete linear programming hierarchy for linear codes"](https://arxiv.org/abs/2112.09221), 13th Innovations in Theoretical Computer Science Conference (ITCS 2022), LIPIcs 215, paper 51: abstract, read 9 December 2026.
- [Claimed statement: `binaryRate_le_combinedVariationalRate`](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/ComparatorChallenges/B_BinaryCodes.lean#L168-L171)

# Strict improvement over the second binary-code rate bound, as a statement

This is the statement that for every real $0<\delta<1/2$, the asymptotic binary code rate satisfies $R(\delta)<R_2(\delta)$. Equivalently, for each such $\delta$ there exists $e>0$ with $R(\delta)\le R_2(\delta)-e$. The comparison uses the second, not the first, MRRW objective. It has been claimed in OpenAI's *Ten Advances in Mathematics and Theoretical Computer Science*, Chapter 2, as Theorem 1.1, $R_2(\delta)\le\kappa_{\rm bin}(\delta)<M_2(\delta)$ (p. 30; version of 6 August 2026), where the second MRRW bound is written $M_2$ and the rate $R_2$; the two forms stated here are claimed statements of OpenAI's `openai/ten-proofs` formal development (revision `94bc0feb`), `binaryRate_lt_mrrw` and `exists_binaryRate_mrrw_improvement`. The source is a preprint; no published version is listed.

Coregliano, Jeronimo and Jones describe determining the best asymptotic rate $R_2(\delta)$ of binary codes as "a longstanding open problem in coding theory" and state, of the Gilbert–Varshamov and McEliece–Rodemich–Rumsey–Welch bounds, "To date these results remain the best known lower and upper bounds on $R_2(\delta)$" (ITCS 2022, abstract).

## Depends on

- [Asymptotic binary code rate and the classical first bound](asymptotic-binary-code-rate.md)
- [Second McEliece–Rodemich–Rumsey–Welch rate](second-mrrw-rate.md)

## Proof depends on

- [Binary code rate bounded by the combined variational rate, as a statement](binary-rate-bounded-by-combined-variational-rate.md)
- [Combined variational rate strictly below the second MRRW rate](combined-variational-rate-strictly-below-second-mrrw.md)

## Sources

- OpenAI, [*Ten Advances in Mathematics and Theoretical Computer Science*](https://cdn.openai.com/pdf/ten-proofs-oai.pdf), Chapter 2 (version of 6 August 2026; a preprint): Theorem 1.1, p. 30.
- L. N. Coregliano, F. G. Jeronimo and C. Jones, ["A complete linear programming hierarchy for linear codes"](https://arxiv.org/abs/2112.09221), 13th Innovations in Theoretical Computer Science Conference (ITCS 2022), LIPIcs 215, paper 51: abstract, read 9 December 2026.
- [Claimed statement: `binaryRate_lt_mrrw`](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/ComparatorChallenges/B_BinaryCodes.lean#L173-L176)
- [Claimed statement: `exists_binaryRate_mrrw_improvement`](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/ComparatorChallenges/B_BinaryCodes.lean#L178-L181)

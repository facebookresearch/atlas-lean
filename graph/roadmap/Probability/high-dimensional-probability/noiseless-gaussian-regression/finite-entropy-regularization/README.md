# Finite-entropy dyadic regularization

The following is claimed in the openai/math noiseless Gaussian regression formal development (revision 3344da59).

Let $Q$ be a dyadic cell in dimension $n$ with uniform law $U_Q$, and let $P$ be a probability measure on $\mathbb R^n$ with $P\ll U_Q$ and finite relative entropy $D_{\rm KL}(P\|U_Q)$. Run the first-heavy refinement for $P$ from $Q$. For all sufficiently large $n$, it terminates $P$-almost surely, and its terminal log is measurable. For every terminal log of positive probability, the final cell is a descendant of $Q$, and the law of $P$ conditioned on that log is regular on it: it gives that cell mass $1$ and each strict descendant at level increment $j$ mass at most $2\cdot2^{-nj/2}$. The depth gain $D$ and the number of attempts $A$ are integrable, and $\mathbb E A\le2(1+\mathbb E D)$. The expected relative entropy of the terminal law to the uniform law on its cell, plus $\frac{n\log2}{4}\,\mathbb E D$, is at most $D_{\rm KL}(P\|U_Q)+2/e$.

## Idea

In the accompanying manuscript, this procedure restores a dyadic mass bound after each block of observations (Section 5, p. 23). Its input is any posterior of finite relative entropy in its current cell, with no bound on its density. The procedure may take unboundedly many steps, yet the expected number of attempts and the expected depth gain are finite. One budget, the incoming relative entropy plus an absolute constant, pays for both the remaining relative entropy and the depth gained, including every decision to stay in the current cell.

## Statements

- [Finite-entropy dyadic regularization with expected depth and attempts](finite-expected-regularization.md)
- [First-heavy refinement with residual attempts](refinement-procedure.md): the procedure, its logs and its terminal laws.
- [Regular laws on a dyadic cell](regular-law.md)
- [First-heavy cells are disjoint and lie above every heavy cell](first-heavy-cells.md)
- [Conditioning on a residual of mass at least one half gives a regular law](regular-after-heavy-residual.md)
- [Measurability of the refinement logs](measurable-refinement-logs.md)
- [Entropy budget along a refinement log](log-entropy-budget.md)
- [Entropy, depth and attempt budgets after finitely many attempts](truncated-budgets.md)
- [Almost-sure termination of the first-heavy refinement](almost-sure-termination.md)
- [Regularity of the terminal conditional laws](terminal-regularity.md)

## Sources

- OpenAI, [*Localization costs and information growth for exact Gaussian observations*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Localization-costs-and-information-growth-for-exact-Gaussian-observations-September-27-2026/paper.pdf#page=23), Section 5, pp. 23–25 (preprint, 27 Sep 2026)

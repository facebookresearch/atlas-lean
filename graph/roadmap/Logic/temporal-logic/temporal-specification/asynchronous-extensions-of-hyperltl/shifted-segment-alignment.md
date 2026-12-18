# Temporal test for one-segment-shifted alignment

Read two infinite concatenations of configuration segments over the same alphabet together, one letter from each word at each time $t\in\mathbb N$, starting at time $0$. Let $b_1,b_2$ hold at exactly the segment starts in the first and second words, respectively. For formulas on these signals, $\mathsf X$ tests the next position, $\mathsf G$ tests every position from the current position onward, and $\alpha\,\mathsf U\,\beta$ requires a position at or after the current position satisfying $\beta$, with $\alpha$ holding at all intervening positions including the current one if it precedes that witness. The test

$$
\mathsf X\bigl((\neg b_1\land\neg b_2)\,\mathsf U\,(\neg b_1\land b_2\land\mathsf X\mathsf G(b_1\leftrightarrow b_2))\bigr)
$$

holds at time $0$ if and only if, numbering segments from $1$, for every integer $i\ge 2$ the $i$th segment of the first word starts at the same time and has the same length as the $(i+1)$st segment of the second word.

## Depends on

- [Segment code for a two-counter configuration](counter-machine-configuration-segment.md)

## Proof depends on

None.

## Sources

- L. Bozzelli, A. Peron, and C. Sánchez, "Expressiveness and Decidability of Temporal Logics for Asynchronous Hyperproperties", CONCUR 2022, LIPIcs 243, article 27, doi:10.4230/LIPIcs.CONCUR.2022.27; arXiv:2207.02956v1, Appendix 7.3, proof of Theorem 3.6, segment-boundary alignment conjunct.

# Strict refinement of a weakly feasible spherical-code tuple, as a statement

This is the statement that the following holds. Let $r\ge0$, let $a=(a_0,\ldots,a_r)$ and $b=(b_0,\ldots,b_{r-1})$ interlace, and suppose the real cutoff $s$ satisfies $0<s\le2\Gamma(a,b)$. There exist a level $r'\ge0$ and interlacing arrays $A=(A_0,\ldots,A_{r'})$ and $B=(B_0,\ldots,B_{r'-1})$ such that

$$ s<2\Gamma(A,B),\qquad \Phi(A,B)<\Phi(a,b). $$

The input may have equality in the spectral constraint. The conclusion is strict in both the spectral constraint and the objective, and the level may change. It has been claimed in OpenAI's `openai/ten-proofs` formal development (revision `94bc0feb`), as `exists_strict_hierarchy_refinement_of_closed`; Chapter 2 of OpenAI's *Ten Advances in Mathematics and Theoretical Computer Science* states that the non-strict constraint $2\Gamma_r\ge s$ follows by approximating its equality boundary with parameters satisfying $2\Gamma_r>s$ (p. 31 (not read; unverified); version of 6 August 2026). The source is a preprint; no published version is listed.

## Depends on

- [Interlaced variational objectives for spherical codes](interlaced-spherical-code-objectives.md)

## Expansion

Separate the next-level construction for positive final coordinate from the same-level opening at a zero final coordinate. Establish the spectral and objective inequalities for each construction, and rule out the zero-final-coordinate case at level zero (derived, not stated in the source). The formal proof splits into cases (derived from the formal proof, not stated in the source): for positive final coordinate $a_r$ it raises the level by one; if $a_r=0$ and $r>0$, it opens the final coordinate at the same level; with $a_0=0$ at level zero the premise is impossible, since then $\Gamma(a,b)=0$.

## Sources

- OpenAI, [*Ten Advances in Mathematics and Theoretical Computer Science*](https://cdn.openai.com/pdf/ten-proofs-oai.pdf), Chapter 2 (version of 6 August 2026; a preprint): the remark after Theorem 1.2, p. 31 (not read; unverified).
- [Claimed statement: `exists_strict_hierarchy_refinement_of_closed`](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/MetricCodes.lean#L42925-L42931) (not read; unverified)
- The only source given for this statement is OpenAI's published material (the openai/ten-proofs repository at revision 94bc0feb), which we have not read; we have not checked the statement against a source.

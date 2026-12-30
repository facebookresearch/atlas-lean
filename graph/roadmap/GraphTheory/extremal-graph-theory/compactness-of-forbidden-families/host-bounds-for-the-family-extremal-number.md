# Bounding the family extremal number host by host

The following is claimed in OpenAI's `openai/ten-proofs` formal development (revision `94bc0feb`), in `familyExtremal_real_le_of_forall_free`.

Let $\mathcal F$ be a finite forbidden family, $n\in\mathbb N$, and $B\ge 0$ a real number. If $|E(G)|\le B$ for every $\mathcal F$-free host $G$ on $[n]$, then $\operatorname{ex}(n,\mathcal F)\le B$, with edge counts and the extremal number viewed as real numbers.

## Depends on

- [The family extremal number on labelled hosts](labelled-family-extremal-number.md)

## Sources

- [Ten Proofs, `familyExtremal_real_le_of_forall_free`](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L8619-L8636)
- The only source given for this statement is OpenAI's published material (the openai/ten-proofs repository at revision 94bc0feb), which we have not read; we have not checked the statement against a source.

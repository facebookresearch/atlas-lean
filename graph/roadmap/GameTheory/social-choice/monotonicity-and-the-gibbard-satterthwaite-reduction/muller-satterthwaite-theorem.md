# Muller–Satterthwaite theorem

Let $A$ be a finite set of alternatives with $\lvert A\rvert\ge 3$, let $N=\{1,\dots,n\}$ with $n\ge 1$, and let $f\colon\mathcal{L}(A)^N\to A$ be a social choice function on profiles of linear orders. If $f$ is onto and Maskin monotonic, then $f$ is dictatorial: there is an agent $d\in N$ such that $f(P)$ is the top alternative of $P_d$ for every profile $P\in\mathcal{L}(A)^N$.

## Remarks

The source's claims beyond the statement above. Endriss (2012, slide 15, Theorem 3) states the theorem for resolute social choice functions on profiles of linear orders over at least three alternatives: a surjective, strongly monotonic rule is a dictatorship, meaning that there is one individual whose top alternative is the outcome at every profile. Slide 13 defines strong monotonicity: if $x$ wins at a profile and every individual who ranks $x$ above some $y$ still does so at a second profile, then $x$ wins at the second profile; the slide notes that this property is also called Maskin monotonicity or strong positive association. Slide 15 adds that the theorem now known under this name is a corollary of the main theorem of Muller and Satterthwaite (1977) together with the Gibbard–Satterthwaite theorem.

## Expansion

1. There are finitely many voters, so the Maskin monotonic rule $f$ is strategy-proof by [Strategy-proofness is equivalent to single-voter and Maskin monotonicity](strategy-proofness-is-equivalent-to-single-voter-and-maskin-monotonicity.md).
2. The rule $f$ is strategy-proof and onto, and its range $A$ has at least three elements, so it is dictatorial by the [Gibbard–Satterthwaite theorem, finiteness form](../gibbard-satterthwaite-theorem/gibbard-satterthwaite-general.md).

## Depends on

- [Social choice functions](../gibbard-satterthwaite-theorem/social-choice-function.md)
- [Onto social choice function](../gibbard-satterthwaite-theorem/is-onto.md)
- [Dictatorial social choice function](../gibbard-satterthwaite-theorem/is-dictatorial.md)
- [Maskin monotonicity and single-voter monotonicity](maskin-monotonicity-and-single-voter-monotonicity.md)

## Proof depends on

- [Strategy-proofness is equivalent to single-voter and Maskin monotonicity](strategy-proofness-is-equivalent-to-single-voter-and-maskin-monotonicity.md)
- [Gibbard–Satterthwaite theorem, finiteness form](../gibbard-satterthwaite-theorem/gibbard-satterthwaite-general.md)

## Sources

- [Ulle Endriss, *Impossibility Theorems*, lecture slides, Computational Social Choice, University of Amsterdam, Autumn 2012](https://staff.fnwi.uva.nl/u.endriss/teaching/comsoc/2012/slides/comsoc-impossibilities.pdf), slide 13 (weak and strong monotonicity) and slide 15 (Theorem 3 and the remark after it).
- Eitan Muller and Mark A. Satterthwaite, *The equivalence of strong positive association and strategy-proofness*, *Journal of Economic Theory* 14(2):412–418, 1977, [doi:10.1016/0022-0531(77)90140-5](https://doi.org/10.1016/0022-0531(77)90140-5), for the theorem (not read; unverified).

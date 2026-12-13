# Lifting generators from the residue vector space

Let $A$ be a commutative local ring, $\mathfrak m$ its maximal ideal, and $M$ a finitely
generated $A$-module. For elements $x_1,\ldots,x_s\in M$, the equality
$M=Ax_1+\cdots+Ax_s$ holds exactly when the classes of the $x_i$ span
$M/\mathfrak mM$ over $k=A/\mathfrak m$.

## Remarks

For any submodule $N$ of a finitely generated module over a commutative local ring,
[IsLocalRing.map_mkQ_eq_top](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/LocalRing/Module.lean#L67 "IsLocalRing.map_mkQ_eq_top") identifies $N=M$ with the condition that the image of $N$ in
$M/\mathfrak mM$ is the whole quotient. Here $N$ is the span of the specified lifts.

## Sources

- J. S. Milne, [*A Primer of Commutative Algebra*](https://www.jmilne.org/math/xnotes/CA.pdf), v4.03, Corollary 3.10, p. 12.
- Yankı Lekili, [*Local rings: Nakayama’s lemma*](https://lekili.duckdns.org/teaching/calg/lec19.pdf), Lecture 19, Proposition 6.17, p. 84, for the equivalence between generation by the chosen lifts and spanning by their residue classes.

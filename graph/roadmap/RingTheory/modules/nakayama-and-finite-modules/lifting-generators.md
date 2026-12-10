# Lifting generators from the residue vector space

Let $A$ be a commutative local ring, $\mathfrak m$ its maximal ideal, and $M$ a finitely
generated $A$-module. For elements $x_1,\ldots,x_s\in M$, the equality
$M=Ax_1+\cdots+Ax_s$ holds exactly when the classes of the $x_i$ span
$M/\mathfrak mM$ over $k=A/\mathfrak m$. Scalars in $k$ act on the quotient by any of
their lifts to $A$.

## Remarks

For any submodule $N$ of a finitely generated module over a commutative local ring,
[IsLocalRing.map_mkQ_eq_top](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/LocalRing/Module.lean#L67 "IsLocalRing.map_mkQ_eq_top") identifies $N=M$ with the condition that the image of $N$ in
$M/\mathfrak mM$ is the whole quotient. Take $N$ to be the span of the chosen elements:
its image is their residue span because $A\to k$ is onto. The test applies to the chosen
lifts, not just to the existence of some generating lifts.

## Sources

- J. S. Milne, [*A Primer of Commutative Algebra*](https://www.jmilne.org/math/xnotes/CA.pdf), version 4.03 (March 23, 2020), Corollary 3.10, p. 12.
- Yankı Lekili, [*Local rings: Nakayama’s lemma*](https://lekili.duckdns.org/teaching/calg/lec19.pdf), Lecture 19, PDF of November 17, 2026, Proposition 6.17, p. 84.

# Hilbert's tenth problem is undecidable over rings of integers of totally real fields, possibly of infinite degree, with a finite extension carrying an elliptic curve of positive rank whose group of points is finitely generated

Let $K_\infty$ be a totally real, possibly infinite, algebraic extension of $\mathbb{Q}$ with a finite extension over which some elliptic curve has a finitely generated group of points of positive rank. Then $\mathbb{Z}$ is existentially definable and Hilbert's tenth problem is undecidable over the ring of integers of $K_\infty$, and also over that of each quadratic extension of $K_\infty$ with a real embedding, and of every quadratic extension of $K_\infty$ when $K_\infty$ has a totally real extension of degree $2$.

An algebraic extension of $\mathbb{Q}$ is *totally real* when every embedding of it into $\mathbb{C}$ has image in $\mathbb{R}$; it may have infinite degree. For an algebraic extension $M$ of $\mathbb{Q}$, $\mathcal{O}_M$ denotes the integral closure of $\mathbb{Z}$ in $M$.

**Theorem (Shlapentokh).** Let $K_\infty$ be a totally real, possibly infinite, algebraic extension of $\mathbb{Q}$. Let $U_\infty$ be a finite extension of $K_\infty$ such that there is an elliptic curve $E$ defined over $U_\infty$ with $E(U_\infty)$ finitely generated and of positive rank.

1. $\mathbb{Z}$ is existentially definable over $\mathcal{O}_{K_\infty}$, and Hilbert's tenth problem over $\mathcal{O}_{K_\infty}$ is undecidable.
2. Let $G_\infty$ be an extension of degree $2$ of $K_\infty$; if $G_\infty$ has no real embeddings, assume in addition that $K_\infty$ has a totally real extension of degree $2$. Then $\mathbb{Z}$ is existentially definable over $\mathcal{O}_{G_\infty}$, and Hilbert's tenth problem over $\mathcal{O}_{G_\infty}$ is undecidable.

Conventions: when $K_\infty$ has infinite degree, $E(U_\infty)$ being finitely generated is a genuine restriction; no other condition is placed on the totally real field. Hilbert's tenth problem over these rings is understood, as in the source, for rings with a computable presentation, with coefficients from the ring.

## Depends on

- [Hilbert's tenth problem over a ring](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/hilbert-s-tenth-problem-over-a-ring.md)
- [Mordell–Weil rank of an elliptic curve](../../arithmetic-geometry/mordell-weil-rank-of-an-elliptic-curve.md)
- [Integral closure of ℤ in a field and the ring of integers of a number field](../../algebraic-number-theory/number-fields-embeddings/ring-of-integers.md)
- [Field](../../../Algebra/rings-and-fields/field.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Diophantine subsets of a ring](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/is-diophantine-set.md)

## Proof depends on


- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)
- [The halting problem is undecidable by multi-stack machines](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halting.md)
- [Coprime denominator ideals for a quotient](quotient-coprime-denominator-ideals.md)
- [Fourth-power descent for norm-one units in the quadratic construction](fourth-power-norm-one-unit-descent.md)

## Expansion

Denef’s finite-index criterion for a curve over $\mathbb Q$ (Proposition 1.3) is the starting point for the elliptic-curve method developed by Denef, Poonen, and Shlapentokh. Unlike the earlier norm-equation approach over infinite extensions, the elliptic-curve construction does not require an infinite cyclic extension and applies to rings of integers. It instead requires a finitely generated group of points of positive rank. A defining equation and the coordinates of a finite generating set lie in a number field inside $U_\infty$; over each larger number field contained in $U_\infty$, the group of points and hence its rank are unchanged. The related [finite-extension rank-preservation theorem](rank-preserving-elliptic-curve-gives-diophantine.md) is not a substitute for the infinite-extension argument.

For the totally real case, the denominator-ideal and quotient-coprimality pages record the notation of Section 3 and the ideal calculation in the proof of Lemma 4.5. The latter takes denominator divisibility as a hypothesis; the elliptic-curve divisibility result in Lemma 4.4 and the square-denominator property in Lemma 4.6 remain separate steps. The quadratic-form and divisibility bounds of Section 3, including Proposition 3.4 as used in Proposition 5.3, also remain separate. The auxiliary Diophantine set in Lemma 5.2, the descent in Proposition 5.3, the finite-base-field formulation of Theorem 5.4, and the passage to the existential definition of $\mathbb Z$ in Theorem 5.6 remain unexpanded.

For the quadratic case, a page records the fourth-power conclusion of Corollary 7.4, with a separate page for the torsion bound from Lemma 11.3. The source obtains torsion from the equal-rank input of Proposition 7.3, which does not have a page here. The alternative proof uses the norm-one unit group of the totally imaginary quadratic extension of $M$ given by adjoining $\sqrt{ad}$; the fixed-field calculation and Dirichlet’s unit theorem are its other inputs. The infinite-order assertion of Corollary 7.4 when $[M:\mathbb Q]\ge 2$, the bounds and approximation of Lemmas 7.5–7.7, the polynomial construction of Theorem 7.8, and the existential definability argument of Theorem 7.9 remain separate steps. Theorem 7.9 requires the base to have a totally real quadratic extension only when the quadratic extension under consideration has no real embedding.

Once $\mathbb Z$ is Diophantine, one can restrict the unknowns of an integer polynomial equation to $\mathbb Z$ by adjoining its defining equations, transferring undecidability by the existing Davis–Putnam–Robinson–Matiyasevich dependency and the reduction of Lemma 1.2. The paper’s results on large subrings and rings of $S$-integers have separate hypotheses; they do not supply either ring-of-integers definition here.

## Sources

- Alexandra Shlapentokh, *Rings of algebraic numbers in infinite extensions of $\mathbb{Q}$ and elliptic curves retaining their rank*, Arch. Math. Logic 48 (2009), no. 1, 77–114, https://doi.org/10.1007/s00153-008-0118-y; clause 1 is Main Theorem A and clause 2 Main Theorem B, stated in Section 2 ("Preliminary results, definitions and the statement of the main theorem") of arXiv:0705.4324v1 and restated there as Theorem 5.6 (following from Theorem 5.4, which is stated relative to number fields) and Theorem 7.9.

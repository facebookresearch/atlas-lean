# Sine-Presburger arithmetic is undecidable with four quantifier blocks

The set of true sentences of Presburger arithmetic extended by the sine function, with quantifiers over the integers, is undecidable already for prenex sentences with four alternating quantifier blocks of at most 3388 variables each.

**Setting (Blanchard and Hieronymi).** Let $\mathcal{L}_{\sin} = \{<, +, 0, 1, \sin, (\lambda_q)_{q \in \mathbb{Q}}\}$, where $\lambda_q(x) = qx$. A *sine-Presburger sentence* ($\sin$-PA sentence) is a first-order $\mathcal{L}_{\sin}$-sentence in prenex normal form, interpreted over the real numbers with all quantifiers ranging over $\mathbb{Z}$:

$$
Q_1 x_1 \in \mathbb{Z}^{n_1} \cdots Q_r x_r \in \mathbb{Z}^{n_r}\; \Phi(x_1, \dots, x_r),
$$

where the $Q_i \in \{\forall, \exists\}$ alternate and $\Phi$ is a Boolean combination of inequalities between terms built from the variables and rational numbers by addition, rational scalar multiplication and nested applications of $\sin$. A sentence is $\exists^K\forall^K\exists^K\forall^K$ if it has four alternating blocks, starting with $\exists$, each of at most $K$ variables.

**Theorem (Blanchard and Hieronymi).** The set of true $\exists^K \forall^K \exists^K \forall^K$ $\sin$-PA sentences, where $K = 3388$, is undecidable (Theorem A of arXiv:2204.00099v2).

Without sine the truth of such sentences is decidable, since [Presburger arithmetic admits quantifier elimination](../../../first-order-logic/quantifier-elimination-for-presburger-arithmetic/quantifier-elimination-for-presburger-arithmetic.md). Under Schanuel's conjecture, the set of true existential $\sin$-PA sentences is decidable (Theorem B of the source), whereas the set of true existential $\log$-PA sentences, with the natural logarithm in place of sine, is undecidable by a direct reduction from Hilbert's tenth problem (Proposition 5.1 of the source). The theory of $(\mathbb{R}, <, +, \sin, \mathbb{Z})$ was known to be undecidable (Hieronymi and Tychonievich); Theorem A sharpens this to sentences quantifying only over the integers, with an explicit bound.

## Depends on

- [Complete theory of a first-order structure](../../../first-order-logic/theory-of-structure.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Member codes every finite subset of the grid](member-codes-every-finite-subset-of-the-grid.md)
- [Admissible and Member are exists-forall definable](member-is-exists-forall-definable.md)

## Expansion

- Derive the coding obstruction for an expansion of $(\mathbb N,<,+)$ by a six-place predicate $P$. A tuple $\mathbf X\in\mathbb N^4$ selects the grid points $(s,t)$ for which $P(\mathbf X,s,t)$ holds. If these slices include every finite subset of $\mathbb N^2$, four numbers suffice to name an arbitrary finite grid configuration. Show how the reduction encodes finite computation histories this way: existential variables supply a code and universal tests check its local constraints. A decision procedure for the resulting $\exists^{50}\forall^3$ sentences with at most $242$ occurrences of $P$ would then decide whether an accepting history exists (used without proof in Blanchard and Hieronymi, 2024, Fact 3.1, citing P. Hieronymi, D. Nguyen and I. Pak, *Presburger arithmetic with algebraic scalar multiplications*, 2021, proof of Theorem 7.1).
- Prove that every $\sin$-PA formula with quantifiers over $\mathbb{N}$ is equivalent to a $\sin$-PA formula with quantifiers over $\mathbb{Z}$ with the same quantifier blocks and block sizes (stated without proof in Blanchard and Hieronymi, 2024, Section 3).

## Sources

- E. Blanchard and P. Hieronymi, "Decidability bounds for Presburger arithmetic extended by sine", *Annals of Pure and Applied Logic* 175(10), 2024, article 103487, doi:[10.1016/j.apal.2024.103487](https://doi.org/10.1016/j.apal.2024.103487); read as arXiv:2204.00099v2 ([arXiv](https://arxiv.org/abs/2204.00099v2)), whose numbering is used: Theorems A and B of the introduction, Section 3 with Fact 3.1, derived from Hieronymi, Nguyen and Pak, and Proposition 5.1 in the conclusion.
- P. Hieronymi, D. Nguyen and I. Pak, "Presburger arithmetic with algebraic scalar multiplications", *Logical Methods in Computer Science* 17(3), 2021, proof of Theorem 7.1.

# The conjugacy and power conjugacy problems are independent

There is a finitely presented group with quadratic Dehn function whose conjugacy problem is undecidable but whose power conjugacy problem is decidable, and a finitely presented group whose power conjugacy problem is undecidable but whose conjugacy problem is decidable.

For a group $G = \langle X \mid R \rangle$, the power conjugacy problem asks for an algorithm that decides, given words $u, v$ over $X^{\pm 1}$, whether there are non-zero integers $k, l$ such that $u^k$ is conjugate to $v^l$ in $G$. Then (Theorem 1.3 of the source):

1. there is a finitely presented group $G$ with undecidable conjugacy problem and decidable power conjugacy problem, and $G$ can be taken with quadratic Dehn function;
2. there is a finitely presented group $H$ with undecidable power conjugacy problem and decidable conjugacy problem.

## Depends on

- [Group](../../../group-basics/group.md)
- [Solvable conjugacy problem for a quotient of a free group](../../decision-problems-in-free-abelianized-extensions/conjugacy-problem-solvable.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on


- [A finitely presented group with quadratic Dehn function and undecidable conjugacy problem](quadratic-dehn-undecidable-conjugacy.md)
- [McCool's group for an injection](mccool-group-presentation.md)
- [Conjugate powers of McCool's paired generators detect the range](mccool-conjugate-powers-range.md)
- [Power conjugacy is undecidable in McCool's group](mccool-power-conjugacy-undecidable.md)
- [Frattini embedding](frattini-embedding.md)

## Expansion

For clause 1, the linked quadratic-Dehn example supplies the existence of a finitely presented group with undecidable conjugacy. The proof uses the same group $G$ throughout: it is built from an $S$-machine with a nonrecursive accepted language, with Lemmas 3.21 and 4.2 giving the Dehn bound and the reduction from language membership to conjugacy. The remaining steps in $G$ are to decide whether each input has finite order (Lemma 7.1), so that two finite-order inputs give a positive answer and a mixed pair gives a negative answer; to obtain recursive bounds on the exponents for infinite-order inputs after the normalization in Section 7 (Lemmas 7.3, 7.6 and 7.7); and to decide conjugacy for the resulting pairs of infinite-order powers (Lemma 6.4, the conjugacy assertion of Theorem 1.4).

For clause 2, the linked pages give McCool's presentation, the range criterion for conjugate nonzero powers of $y_r$ and $z_r$, and the consequent undecidability of power conjugacy in $\Pi_2$. The word and conjugacy problems for $\Pi_2$ still need justification: Section 7 cites McCool for the word problem and uses the free product of abelian groups to deduce conjugacy decidability. The definition of a Frattini embedding is linked, but the two existence theorems remain: the embedding of $\Pi_2$ in a two-generated group $K$ with decidable conjugacy (reference [24], Theorem 3 and Lemma 8(6)), and the Frattini embedding of $K$ in a finitely presented group $H$ with decidable conjugacy (reference [23], Theorem 1.1). Because both embeddings reflect conjugacy and commute with taking integer powers, they carry the undecidability reduction from $\Pi_2$ to $H$.

## Sources

- A. Yu. Olshanskii and M. V. Sapir, "Algorithmic problems in groups with quadratic Dehn function", Groups, Geometry, and Dynamics 16 (2022), no. 4, 1289–1339, https://doi.org/10.4171/GGD/694; read in arXiv:2012.10417v1 (Theorem 1.3 with its proof in Section 7, Theorem 1.4 and Lemmas 7.1, 7.3, 7.6 and 7.7 of arXiv:2012.10417v1).

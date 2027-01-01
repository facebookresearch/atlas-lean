# PALC indistinguishability of grid points

In a model $M=(S,\sim,V)$ of the grid formula for agents $h,v,s$, let $A$ and $B$ be grid points, that is, classes of $\sim_s$. Write $M_a\models\chi$ for truth at the state $a$. The points $A$ and $B$ are **PALC-indistinguishable** if, for each formula $\chi$ of public announcement logic with common knowledge,

$$
(\exists a\in A,\ M_a\models\chi)\quad\Longleftrightarrow\quad(\exists b\in B,\ M_b\models\chi).
$$

The formulas may use public announcements and common knowledge but not the arbitrary announcement quantifier $[!]$. The witnesses are chosen for each formula separately.

## Depends on

- [Grid points and their coordinate labels](labels-of-grid-points.md), for the classes being compared.
- [Quantified public announcement logics with common knowledge](../quantified-announcement-logics-with-common.md), for the PALC fragment and its truth relation.

## Proof depends on

None; this is a definition.

## Sources

- R. Galimullin and L. B. Kuijer, [*Satisfiability of Arbitrary Public Announcement Logic with Common Knowledge is Σ¹₁-hard*](https://arxiv.org/pdf/2307.05060v1), TARK 2023, *Electronic Proceedings in Theoretical Computer Science* **379** (2023), 260–271, arXiv:2307.05060v1, §2, the fragment after Definition 2.1 and Definitions 2.2–2.3; §3.1, proof of Lemma 2, the meaning of indistinguishability in Claim 1.

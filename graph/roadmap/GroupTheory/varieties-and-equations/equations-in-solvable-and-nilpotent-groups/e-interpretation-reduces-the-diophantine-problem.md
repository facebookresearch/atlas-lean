# Interpretability by equations reduces one Diophantine problem to another

Let $\mathcal A$ and $\mathcal M$ be finitely generated algebraic structures in finite languages $L_{\mathcal A}$ and $L_{\mathcal M}$. Coefficients are given as terms in fixed finite generating sets. The *Diophantine problem* of such a structure asks whether a given finite system of equations over it is solvable in it. Suppose that $\mathcal A$ is [interpretable by equations](interpretability-by-equations.md) in $\mathcal M$, with coordinate map $\phi\colon D \to \mathcal A$, $D \subseteq \mathcal M^k$.

**Lemma (Garreta, Miasnikov and Ovchinnikov).** Some algorithm turns each finite system $S(x_1, \ldots, x_r)$ of equations over $\mathcal A$ into a finite system $S^*(\bar y, \bar z)$ of equations over $\mathcal M$, where $\bar y$ consists of $r$ blocks of $k$ variables, with these properties. If $(\bar b, \bar c)$ is a solution of $S^*$ in $\mathcal M$, then each block of $\bar b$ lies in $D$ and the images of the blocks under $\phi$ form a solution of $S$ in $\mathcal A$. Conversely, every solution of $S$ in $\mathcal A$ arises in this way from some solution of $S^*$ in $\mathcal M$. In particular, $S$ has a solution in $\mathcal A$ if and only if $S^*$ has one in $\mathcal M$.

**Corollary (Kharlampovich and Miasnikov).** If the Diophantine problem of $\mathcal A$ is not [decidable by a multi-stack machine](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md), neither is that of $\mathcal M$, where a system is a finite list of pairs of terms $(t_1, t_2)$, each read as the equation $t_1 = t_2$, over the fixed generating set and the variables, and such lists are coded by natural numbers through a standard primitive-recursive coding.

## Remarks

The source's claims beyond the statement above.

- The algorithm of the lemma runs in polynomial time, so the Diophantine problem of $\mathcal A$ reduces in polynomial time to that of $\mathcal M$ (Lemma 4 and Corollary 1, p. 7).

## Depends on

- [Interpretability by equations](interpretability-by-equations.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

Dependencies not recorded.

## Expansion

A good expansion breaks down the proof of the lemma, which is in the work of Garreta, Miasnikov and Ovchinnikov cited below (not read; unverified); the source states the lemma without proof, citing that work (p. 7).

## Sources

- O. Kharlampovich and A. Miasnikov, "The Diophantine problem in iterated wreath products of free abelian groups is undecidable", *International Journal of Algebra and Computation*, Online Ready (published online 14 May 2026), pp. 1–14, doi:10.1142/S0218196726400096 (not read; unverified); read in arXiv:2502.09442v1, <https://arxiv.org/abs/2502.09442v1>: §3.2, Lemma 4 and Corollary 1, p. 7, under the source's standing assumption there of finite languages and finitely generated structures. The source quotes the lemma, without proof, from the work of Garreta, Miasnikov and Ovchinnikov listed next.
- A. Garreta, A. Miasnikov and D. Ovchinnikov, "Diophantine problems in solvable groups", *Bulletin of Mathematical Sciences* 10(1), 2020 (not read; unverified), the work that Kharlampovich and Miasnikov cite for the lemma (p. 7).

# An accepted input gives a finite countermodel

**Lemma (finite-separation step in the proof of Kharlampovich, Myasnikov and Sapir, Theorem 6.1).** Fix a prime $p$ (for example, $p=2$). Let $\mathcal A_p$ be the variety of abelian groups of exponent dividing $p$, $\mathcal A$ the variety of abelian groups, and $\mathcal N_5$ the variety of nilpotent groups of class at most $5$. For varieties $\mathcal U$ and $\mathcal W$, their product $\mathcal U\mathcal W$ consists of groups with a normal subgroup in $\mathcal U$ and corresponding quotient in $\mathcal W$. Write $\mathcal Z\mathcal W$ for the variety of central extensions of groups in $\mathcal W$. Put $\mathcal V=\mathcal A_p^2\mathcal A\cap\mathcal Z\mathcal N_5\mathcal A$, where $\mathcal A_p^2=\mathcal A_p\mathcal A_p$ and $\mathcal Z$ acts on the product $\mathcal N_5\mathcal A$.

Let $G$ be a group given by a finite presentation with the distinguished generators of the input-sentence construction, and assume $G\in\mathcal V$. Fix an integer $\epsilon\ge0$, representing the input starting in state $1$ with counters $(\epsilon,0,1,0)$, and let $w(\epsilon)$ and $\sigma_\epsilon$ be its word and sentence. If $w(\epsilon)$ has nonidentity image in a finite quotient $H$ of $G$, then $H$ falsifies $\sigma_\epsilon$, lies in $\mathcal V$, and is solvable of derived length at most $3$. The finite-separation condition is the hypothesis supplied by acceptance for the particular machine in Theorem 6.1.

**Proof.** Use the images of the presentation generators in $H$ as the tuple of values for the universally quantified variables. Every defining relator evaluates to the identity on that tuple, but $w(\epsilon)$ does not. Thus the tuple falsifies the implication in $\sigma_\epsilon$. Since a variety is closed under quotients, $H\in\mathcal V$. In particular, $H$ belongs to $\mathcal A_p^2\mathcal A$, which is contained in the product of three copies of $\mathcal A$, the variety of groups of derived length at most $3$.

## Depends on

- [The universal sentence attached to a machine input](machine-input-universal-sentence.md)
- [Varieties of groups](../axiomatizable-classes-of-groups/is-variety.md)
- [Derived length of a solvable group](../../soluble-finite-groups/derived-series-and-solvability/derived-length.md)

## Sources

- O. Kharlampovich, A. Myasnikov and M. Sapir, “Algorithmically complex residually finite groups”, Bulletin of Mathematical Sciences 7 (2017), no. 2, 309–352, https://doi.org/10.1007/s13373-017-0103-z; arXiv:1204.6506v5, Section 4 (p. 18) for products of varieties and the solvable varieties, Section 4.1 (p. 19) for the prime, and the proof of Theorem 6.1 (pp. 28–29) for the simulation variety and the accepted-input case.

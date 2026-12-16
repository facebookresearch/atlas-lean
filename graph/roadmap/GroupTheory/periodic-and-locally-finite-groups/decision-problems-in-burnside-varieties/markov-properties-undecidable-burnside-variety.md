# Markov-type properties are undecidable in Burnside varieties of large odd composite exponent

For every large enough odd composite exponent $n$, the analogue of the Adian–Rabin theorem holds in the variety of groups of exponent $n$: no property with a positive witness and a negative witness that persists to overgroups is decidable from finite presentations relative to that variety.

Let $\mathfrak{B}_n$ be the Burnside variety of all groups of exponent $n$ (groups in which $g^n = 1$ for every $g$). A group in $\mathfrak{B}_n$ is finitely presented relative to $\mathfrak{B}_n$ if it is the quotient of a finitely generated free Burnside group $\mathbf{B}(S, n) = F(S) / F(S)^n$ by the normal closure of a finite subset; a finite presentation $\langle S \mid R \rangle$ relative to $\mathfrak{B}_n$ defines the group $\langle S \mid R \rangle / \langle S \mid R \rangle^n$.

There is a critical exponent $n_0$ such that the following holds for every odd integer $n \ge n_0$ that is not prime. Let $\mathcal{P}$ be a subclass of $\mathfrak{B}_n$ for which there are groups $G_+, G_- \in \mathfrak{B}_n$, finitely presented relative to $\mathfrak{B}_n$, such that

1. $G_+$ belongs to $\mathcal{P}$, and
2. no group of exponent $n$ containing $G_-$ as a subgroup belongs to $\mathcal{P}$.

Then no algorithm takes as input a finite presentation relative to $\mathfrak{B}_n$ and decides whether the group it defines belongs to $\mathcal{P}$ (Theorem 2.9 of the source, stated in the introduction as Theorem 1.2). In particular, for such $n$, being trivial, finite, cyclic, abelian, nilpotent, solvable or amenable is undecidable from finite presentations relative to $\mathfrak{B}_n$ (Corollary 2.10, stated in the introduction as Corollary 1.3).

## Depends on

- [Groups finitely presented in a Burnside variety](../higman-embedding-in-burnside-varieties/burnside-presented.md)
- [Group](../../group-basics/group.md)
- [Abelian group](../../group-basics/abelian-group.md)
- [Amenable group (Følner condition)](../../../Geometry/geometric-group-theory/amenable-groups/is-amenable.md)
- [Varieties of groups](../../varieties-and-equations/axiomatizable-classes-of-groups/is-variety.md)
- [Free Burnside group](../free-burnside-groups/free-burnside-group.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Expansion

- Define a subset $R$ of a free product $F=F_1\ast\cdots\ast F_m$ to be *symmetrized* if every element of $R$ is cyclically reduced (its normal form $g_1\cdots g_\ell$, with each $g_i$ a nontrivial element of one factor and consecutive $g_i$ in different factors, has $\ell=1$ or $g_1$ and $g_\ell$ in different factors; the number $\ell$ is the syllable length $|g|_\ast$) and, for every $r\in R$, all weakly cyclic conjugates of $r$ and $r^{-1}$ lie in $R$ (Coulon and Gruber, 2019, §2.2, paragraph before Definition 2.6, arXiv p. 9).
- Define a symmetrized subset $R$ of $F$ to satisfy the *power-free $C'_\ast(\lambda,p)$ condition*, for $\lambda\in(0,1)$ and $p\in\mathbb N$, if every $r\in R$ has syllable length $|r|_\ast>1/\lambda$ and is not a proper power, every piece $u$ of $r$ (an element with $r_1=uv_1$ and $r_2=uv_2$ weakly reduced for some $r_1\neq r_2$ in $R$, with $r=uv$ weakly reduced) has $|u|_\ast<\lambda|r|_\ast$, and no $r\in R$ can be written weakly reduced as $r=w^kv$ with $w$ cyclically reduced, $|w|_\ast>1$ and $k>p$ (Coulon and Gruber, 2019, Definitions 2.6 and 2.7, arXiv pp. 9–10).
- Prove that for every odd integer $n$ that is not prime and is large enough there is a group in $\mathfrak{B}_n$, finitely presented relative to $\mathfrak{B}_n$, whose word problem is unsolvable (used without proof in Coulon and Gruber, 2019, proof of Theorem 2.9, citing Kharlampovich, *The word problem for the Burnside varieties*, J. Algebra 173 (1995), 613–621).
- Prove that for every $p\ge1$ there is $n_p$ such that for every odd $n\ge n_p$, every free product $F=F_1\ast\cdots\ast F_m$ with no factor having even torsion and every symmetrized subset $R$ of $F$ satisfying the power-free $C'_\ast(1/6,p)$ condition, the group $G=F/\langle\langle R\rangle\rangle$ has a quotient $Q_n$ in which every factor $F_k$ embeds, every element not conjugate into a factor has order dividing $n$, and $Q_n=G/G^n$ when every factor lies in $\mathfrak{B}_n$ (Coulon and Gruber, Theorem 2.8).
- Prove that the exponents in the relations of the group built from a word $w$ in the proof of Theorem 2.9 can be chosen, independently of $w$, so that the relations satisfy the power-free $C'_\ast(1/6,10)$ condition (stated without proof in Coulon and Gruber, 2019, proof of Theorem 2.9).

## Sources

- R. Coulon and D. Gruber, "Small cancellation theory over Burnside groups", Advances in Mathematics 353 (2019), 722–775, https://doi.org/10.1016/j.aim.2019.05.029; arXiv:1705.09651v3 (Theorem 2.9 and Corollary 2.10 in Section 2.3, "Decision problems and Rips' construction", stated in the introduction as Theorem 1.2 and Corollary 1.3, and Theorem 2.8 used in the proof, of arXiv:1705.09651v3).

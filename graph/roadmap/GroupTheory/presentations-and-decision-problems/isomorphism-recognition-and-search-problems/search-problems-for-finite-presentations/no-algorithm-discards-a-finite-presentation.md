# No algorithm discards a finite presentation while preserving a non-trivial group

Fix an integer $k > 0$. There is no [algorithm](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md) that, on input of $k+1$ [finite presentations](../../finite-generation-and-presentation/generators-and-relations/presented-group.md) $P_0,\ldots,P_k$ of [groups](../../../group-basics/group.md), at least one of which presents a non-trivial group, removes one presentation $P_i$ so that at least one of the remaining presentations $P_j$, with $j \neq i$, still presents a non-trivial group.

## Depends on

- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Group presented by generators and relations](../../finite-generation-and-presentation/generators-and-relations/presented-group.md)
- [Group](../../../group-basics/group.md)

## Proof depends on

- [No partial recursive selector preserves non-containment in a recursively enumerable set](no-recursive-discard-preserves-noncontainment.md)

## Expansion

- Prove that an explicit recursive procedure, on input of $m,n \in \mathbb{N}$, produces a finite presentation $\Pi_{m,n}$ whose presented group is trivial if and only if $n \in W_m$, where $W_m$ is the domain of the $m$-th partial recursive function (Chiodo, 2010, arXiv:1002.2786v3, §2, Theorem 2.6 and the paragraph before it, p. 6).
- Prove Boone's theorem that from the $m$th Turing machine one constructs a finite presentation $B(T_m)$ and words $\beta(s_1^{n+1})$ with $\beta(s_1^{n+1})=e$ in $B(T_m)$ if and only if $n\in W_m$ (used without proof in Chiodo, 2010, arXiv:1002.2786v3, §2, Theorem 2.3, citing J. Rotman, *An introduction to the theory of groups*, Springer, 1995, Lemma 12.7).
- Prove the Adian–Rabin theorem in Gordon's form: there is a uniform construction that, for each finite presentation $P=\langle X\mid R\rangle$ and each word $w\in W(X)$, produces a finite presentation $P(w)$ and an explicit homomorphism $\varphi\colon\overline{P}\to\overline{P(w)}$ such that $\varphi$ is an embedding when $w\ne e$ in $\overline{P}$ and $\overline{P(w)}=\{1\}$ when $w=e$ in $\overline{P}$ (used without proof in Chiodo, 2010, arXiv:1002.2786v3, §2, Theorem 2.4, p. 5, citing S. I. Adian, *Finitely presented groups and algorithms*, Dokl. Akad. Nauk SSSR 117 (1957), M. O. Rabin, *Recursive unsolvability of group theoretic problems*, Ann. of Math. 67 (1958), and, for the construction used, C. Gordon, *Some embedding theorems and undecidability questions for groups*, 1995).

## Sources

- M. Chiodo, "Finding non-trivial elements and splittings in groups", Journal of Algebra 331 (2011), no. 1, 271–284, https://doi.org/10.1016/j.jalgebra.2010.12.013; arXiv:1002.2786v3 (Lemma 4.1 and its proof).

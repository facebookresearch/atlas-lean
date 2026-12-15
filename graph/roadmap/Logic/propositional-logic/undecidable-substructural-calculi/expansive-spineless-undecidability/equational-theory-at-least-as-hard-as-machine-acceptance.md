# The equational theory of a negatively n-potent variety containing a machine algebra is at least as hard as acceptance

Let $M$ be an and-branching counter machine with set $\mathrm{Acc}(M)$ of accepted instantaneous descriptions, and let $\mathcal V$ be a subvariety of the variety $\mathsf{CRL}$ of [commutative residuated lattices](../simple-and-spineless-equations-over.md) that is [negatively $n$-potent](negatively-n-potent-and-expansive-varieties.md) for some $n \ge 1$ and contains the algebra $\mathbf W^+_M$. Then deciding membership in the equational theory of $\mathcal V$ is at least as hard as deciding membership in $\mathrm{Acc}(M)$.

## Depends on

- [Negatively n-potent and expansive varieties of commutative residuated lattices](negatively-n-potent-and-expansive-varieties.md)
- [Simple and spineless equations over commutative residuated lattices](../simple-and-spineless-equations-over.md)

## Proof depends on

- [Quasiequations are equivalent to equations in negatively n-potent varieties](quasiequations-as-equations-in-negatively-n-potent-varieties.md)

## Expansion

- Define and-branching $k$-counter machine (Galatos and St. John, Section 3).
- Define the instantaneous descriptions of an and-branching counter machine (Galatos and St. John, Section 3).
- Define the set $\mathrm{Acc}(M)$ of accepted instantaneous descriptions of an and-branching counter machine $M$ (Galatos and St. John, Section 3).
- Define the quasiequation $\mathrm{acc}_M(u)$ for an instantaneous description $u$ (Galatos and St. John, Section 4).
- Define the residuated frame $\mathbf W_M$ of an and-branching counter machine $M$ (Galatos and St. John, Section 4).
- Define the Galois algebra $\mathbf W^+_M$ of the residuated frame $\mathbf W_M$ (Galatos and St. John, Section 4).
- Prove that if $\mathcal V$ is a variety of residuated lattices containing $\mathbf W^+_M$ then for every instantaneous description $u$ of $M$, $\mathcal V$ satisfies $\mathrm{acc}_M(u)$ if and only if $u \in \mathrm{Acc}(M)$ (Galatos and St. John, Lemma 4.4).
- Prove that for every instantaneous description $u$ of $M$ the quasiequation $\mathrm{acc}_M(u)$ is equivalent over $\mathsf{CRL}$ to the quasiequation $\mathop{\&}_{s \le t \in P} 1 \le (s \to t) \Longrightarrow 1 \le (u \to q_f)$, where $P$ is the set of instructions of $M$ and $q_f$ is its final state (stated without proof in Galatos and St. John, Section 5.3).

## Sources

- Nikolaos Galatos and Gavin St. John, "Most simple extensions of $\mathsf{FL_e}$ are undecidable", *The Journal of Symbolic Logic* 87(3):1156–1200, 2022, doi:10.1017/jsl.2021.46; read as arXiv:2005.00645v1, <https://arxiv.org/abs/2005.00645v1>: Sections 3 and 4, Lemma 4.4, and Theorem 5.7.

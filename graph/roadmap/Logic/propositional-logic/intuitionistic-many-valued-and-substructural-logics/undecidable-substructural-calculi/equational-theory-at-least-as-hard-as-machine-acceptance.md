# The equational theory of a negatively n-potent variety containing a machine algebra is at least as hard as acceptance

Let $M$ be an [and-branching counter machine](spineless-crl-word-problem/and-branching-counter-machines.md) with set $\mathrm{Acc}(M)$ of accepted instantaneous descriptions, and let $\mathcal V$ be a subvariety of the variety $\mathsf{CRL}$ of [commutative residuated lattices](simple-and-spineless-equations-over.md) that is [negatively $n$-potent](expansive-equations-give-negative-potency.md) for some $n \ge 1$ and contains the [Galois algebra $\mathbf W^+_M$](spineless-crl-word-problem/machine-residuated-frame.md) of $M$. Then deciding membership in the equational theory of $\mathcal V$ is at least as hard as deciding membership in $\mathrm{Acc}(M)$.

## Depends on

- [And-branching counter machines](spineless-crl-word-problem/and-branching-counter-machines.md)
- [Residuated frame and acceptance quasiequations of an and-branching counter machine](spineless-crl-word-problem/machine-residuated-frame.md)
- [Simple and spineless equations over commutative residuated lattices](simple-and-spineless-equations-over.md)
- [Expansive equations make commutative residuated lattices negatively potent](expansive-equations-give-negative-potency.md), for negative $n$-potency

## Proof depends on

- [Word problem reduction from and-branching counter machine acceptance](spineless-crl-word-problem/word-problem-reduction-from-acm.md), for the acceptance quasiequations
- [Deduction theorem for negatively potent commutative residuated lattices](deduction-theorem-for-negatively-potent-crl.md)

## Proof sketch

Let $P$ be the set of instructions of $M$ and $q_f$ its final state. An instantaneous description $u$ lies in $\mathrm{Acc}(M)$ if and only if $\mathcal V$ satisfies the quasiequation $\mathrm{acc}_M(u)$ (Lemma 4.4). Over $\mathsf{CRL}$ this quasiequation is equivalent to $\mathop{\&}_{s \le t \in P} 1 \le (s \to t) \Longrightarrow 1 \le (u \to q_f)$, which by the deduction theorem in the form of Lemma 5.6 holds in $\mathcal V$ if and only if $\mathcal V$ satisfies the equation $\bigl(1 \wedge \bigwedge_{s \le t \in P} (s \to t)\bigr)^n \le (u \to q_f)$. This equation is computed from $u$.

## Expansion

- Prove that for every instantaneous description $u$ of $M$ the quasiequation $\mathrm{acc}_M(u)$ is equivalent over $\mathsf{CRL}$ to the quasiequation $\mathop{\&}_{s \le t \in P} 1 \le (s \to t) \Longrightarrow 1 \le (u \to q_f)$, where $P$ is the set of instructions of $M$ and $q_f$ is its final state (stated without proof in Galatos and St. John, 2022, Section 5.3).

## Sources

- Nikolaos Galatos and Gavin St. John, "Most simple extensions of $\mathsf{FL_e}$ are undecidable", *The Journal of Symbolic Logic* 87(3):1156–1200, 2022, doi:10.1017/jsl.2021.46; read as arXiv:2005.00645v1, <https://arxiv.org/abs/2005.00645v1>: Sections 3 and 4, Lemma 4.4, and Theorem 5.7.

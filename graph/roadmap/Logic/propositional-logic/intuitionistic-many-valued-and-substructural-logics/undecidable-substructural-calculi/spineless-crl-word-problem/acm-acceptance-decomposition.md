# Decomposition of and-branching counter machine acceptance

Let $\mathtt{M} = (\mathtt{R}_k, \mathtt{Q}, \mathtt{P}, q_f)$ be an [and-branching $k$-counter machine](and-branching-counter-machines.md).

1. For all $s, t \in A_{\mathtt{M}}$, if $s \leq_{\mathtt{M}} t$, then there exists a finite computation witnessing $s \leq_{\mathtt{M}} t$, and moreover $s \in \mathtt{ID}(\mathtt{M})$ if and only if $t \in \mathtt{ID}(\mathtt{M})$.
2. For all $s, t, t' \in A_{\mathtt{M}}$, $t \vee t' \leq_{\mathtt{M}} s$ if and only if there exist $s', s'' \in A_{\mathtt{M}}$ such that $s = s' \vee s''$ in $\mathbf{A}_{\mathtt{M}}$, $t \leq_{\mathtt{M}} s'$, and $t' \leq_{\mathtt{M}} s''$.
3. $\mathrm{Acc}(\mathtt{M}) \subseteq \mathtt{ID}(\mathtt{M})$, and every intermediate term in a computation ending in a final ID belongs to $\mathtt{ID}(\mathtt{M})$.
4. For all $u, v \in A_{\mathtt{M}}$, $u \vee v \in \mathrm{Acc}(\mathtt{M})$ if and only if $u \in \mathrm{Acc}(\mathtt{M})$ and $v \in \mathrm{Acc}(\mathtt{M})$.

## Depends on

- [And-branching counter machines](and-branching-counter-machines.md)

## Proof depends on

None.

## Sources

- Nikolaos Galatos and Gavin St. John, "Most simple extensions of $\mathsf{FL_e}$ are undecidable", *The Journal of Symbolic Logic* 87(3):1156–1200, 2022, doi:10.1017/jsl.2021.46 (not read; unverified); read as arXiv:2005.00645v1, <https://arxiv.org/abs/2005.00645v1>: Section 3, Lemmas 3.1 and 3.4 of arXiv:2005.00645v1.

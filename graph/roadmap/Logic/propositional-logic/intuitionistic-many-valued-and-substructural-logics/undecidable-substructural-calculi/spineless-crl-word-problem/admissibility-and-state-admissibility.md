# Machine-algebra satisfaction from admissibility and state-admissibility of non-mingly equations

Let $\mathtt{M} = (\mathtt{R}_k, \mathtt{Q}, \mathtt{P}, q_f)$ be an [and-branching $k$-counter machine](and-branching-counter-machines.md) and let $[D]$ be a [simple equation](../simple-and-spineless-equations-over.md), with the [admissibility notions and frame $\mathbf{W}_{D\mathtt{M}}$](admissibility-and-mingly-equations.md).

1. For all $u, v \in A_{\mathtt{M}}$, $u \vee v \in \mathrm{Acc}(D\mathtt{M})$ if and only if $u \in \mathrm{Acc}(D\mathtt{M})$ and $v \in \mathrm{Acc}(D\mathtt{M})$ (Lemma 6.1).
2. The Galois algebra $\mathbf{W}_{D\mathtt{M}}^+$ belongs to $\mathsf{CRL} + [D]$ (Lemma 6.2). Hence if $[D]$ is admissible in $\mathtt{M}$, then $\mathbf{W}_{\mathtt{M}}^+ = \mathbf{W}_{D\mathtt{M}}^+ \in \mathsf{CRL} + [D]$ (Lemma 6.3).
3. Every [spineless](../simple-and-spineless-equations-over.md) simple equation is [non-mingly](admissibility-and-mingly-equations.md) (Lemma 6.4).
4. The following are equivalent (Lemma 6.5):
   - $[D]$ is state-admissible in $\mathtt{M}$,
   - $\mathrm{Acc}(D\mathtt{M}) \subseteq \mathtt{ID}(\mathtt{M})$,
   - $[D]$ is non-mingly.

In particular, a non-mingly simple equation $[D]$ is admissible in $\mathtt{M}$ if and only if $[D]$ is register-admissible in $\mathtt{M}$.

## Depends on

- [Admissibility of simple equations in counter machines and mingly equations](admissibility-and-mingly-equations.md)
- [Residuated frame and acceptance quasiequations of an and-branching counter machine](machine-residuated-frame.md)
- [Simple and spineless equations over commutative residuated lattices](../simple-and-spineless-equations-over.md)

## Proof depends on

- [Decomposition of and-branching counter machine acceptance](acm-acceptance-decomposition.md)
- [Galois algebras of commutative residuated frames and simple-equation satisfaction](galois-algebra-and-simple-equations.md)

## Sources

- Nikolaos Galatos and Gavin St. John, "Most simple extensions of $\mathsf{FL_e}$ are undecidable", *The Journal of Symbolic Logic* 87(3):1156–1200, 2022, doi:10.1017/jsl.2021.46 (not read; unverified); read as arXiv:2005.00645v1, <https://arxiv.org/abs/2005.00645v1>: Section 6, Lemmas 6.1–6.5 of arXiv:2005.00645v1.

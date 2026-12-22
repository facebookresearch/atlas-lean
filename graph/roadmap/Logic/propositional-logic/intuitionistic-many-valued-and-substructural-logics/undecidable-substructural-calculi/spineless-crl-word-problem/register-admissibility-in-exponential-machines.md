# Register-admissibility in exponential counter machines under the two-variable power condition

Let $[D]$ be an $n$-variable [simple equation](../simple-and-spineless-equations-over.md), let $\mathtt{M} = (\mathtt{R}_2, \mathtt{Q}, \mathtt{P}, q_f)$ be an [and-branching $2$-counter machine](and-branching-counter-machines.md), and let $K > 1$ be an integer, with [exponential simulation $\mathtt{M}_K$](exponential-counter-machines.md), [admissibility notions](admissibility-and-mingly-equations.md), and [condition $(\star\star K)$](star-conditions-and-blockings.md).

1. If a $1$-variable substitution $\sigma \in \mathbb{F}_n^\top$ satisfies $\sigma d = 0$ for every $d \in D$, then $\sigma = \mathbf{0}$ (Lemma 7.12).
2. The zero-test submachine $\varnothing$ is register-admissible for every simple equation $[D]$, and the end program is register-admissible for every non-mingly simple equation $[D]$ (Lemma 7.13).
3. If $[D]$ is non-mingly and satisfies $(\star\star K)$, then $[D]$ is register-admissible in $\mathtt{M}_K$ (Lemma 7.15).
4. Consequently, if $\Gamma$ is a finite set of non-mingly simple equations and $K > 1$ is a common integer such that every $[D] \in \Gamma$ satisfies $(\star\star K)$, then there exists a $2$-ACM $\tilde{\mathtt{M}}$ such that $\mathrm{Acc}(\tilde{\mathtt{M}}_K)$ is undecidable and the Galois algebra $\mathbf{W}_{\tilde{\mathtt{M}}_K}^+$ belongs to $\mathsf{CRL} + \Gamma$; hence every [variety](../../../../../Algebra/algebraic-identities/undecidable-properties-of-finite-algebras/varieties-of-algebras.md) $\mathcal{V}$ with $\mathsf{CRL} + \Gamma \subseteq \mathcal{V} \subseteq \mathsf{RL}$ has an undecidable word problem (already in its $\{\vee, \cdot, 1\}$-reduct), meaning not [decidable by a multi-stack machine](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md).

## Depends on

- [Exponential simulation of and-branching two-counter machines](exponential-counter-machines.md)
- [Admissibility of simple equations in counter machines and mingly equations](admissibility-and-mingly-equations.md)
- [Exponential power conditions, matrix blockings, and blocking solutions](star-conditions-and-blockings.md)
- [Residuated frame and acceptance quasiequations of an and-branching counter machine](machine-residuated-frame.md)
- [Simple and spineless equations over commutative residuated lattices](../simple-and-spineless-equations-over.md)
- [Varieties of algebras](../../../../../Algebra/algebraic-identities/undecidable-properties-of-finite-algebras/varieties-of-algebras.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Decomposition of and-branching counter machine acceptance](acm-acceptance-decomposition.md)
- [Machine-algebra satisfaction from admissibility and state-admissibility of non-mingly equations](admissibility-and-state-admissibility.md)
- [Faithfulness and undecidability of the exponential simulation](exponential-machine-faithfulness.md)
- [Word problem reduction from and-branching counter machine acceptance](word-problem-reduction-from-acm.md)

## Sources

- Nikolaos Galatos and Gavin St. John, "Most simple extensions of $\mathsf{FL_e}$ are undecidable", *The Journal of Symbolic Logic* 87(3):1156–1200, 2022, doi:10.1017/jsl.2021.46 (not read; unverified); read as arXiv:2005.00645v1, <https://arxiv.org/abs/2005.00645v1>: Sections 7.4–7.5, Lemmas 7.12, 7.13, and 7.15, and Corollary 7.16 of arXiv:2005.00645v1.

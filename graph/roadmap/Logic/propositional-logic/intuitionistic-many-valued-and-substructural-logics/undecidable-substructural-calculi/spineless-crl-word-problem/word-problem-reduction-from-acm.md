# Word problem reduction from and-branching counter machine acceptance

Let $\mathtt{M} = (\mathtt{R}_k, \mathtt{Q}, \mathtt{P}, q_f)$ be an [and-branching $k$-counter machine](and-branching-counter-machines.md) with [residuated frame $\mathbf{W}_{\mathtt{M}}$, Galois algebra $\mathbf{W}_{\mathtt{M}}^+$, and acceptance quasiequations $\mathrm{acc}_{\mathtt{M}}(u)$](machine-residuated-frame.md), and let $\mathcal{V}$ be a [variety](../../../../../Algebra/algebraic-identities/undecidable-properties-of-finite-algebras/varieties-of-algebras.md) of [residuated lattices](../simple-and-spineless-equations-over.md) ($\mathcal{V} \subseteq \mathsf{RL}$) such that $\mathbf{W}_{\mathtt{M}}^+ \in \mathcal{V}$.

1. For every instantaneous description $u \in \mathtt{ID}(\mathtt{M})$, $u \in \mathrm{Acc}(\mathtt{M})$ if and only if $\mathcal{V} \models \mathrm{acc}_{\mathtt{M}}(u)$ (Lemma 4.4 of the source).
2. Consequently, the computable map sending $u \in \mathtt{ID}(\mathtt{M})$ to the pair of $\{\vee, \cdot, 1\}$-terms $(u \vee q_f, q_f)$ over the fixed finite presentation $\langle \mathtt{Q} \cup \mathtt{R}_k, \mathtt{P}_{\mathrm{com}} \rangle$ is a many-one reduction from membership in $\mathrm{Acc}(\mathtt{M})$ to the [word problem](../simple-and-spineless-equations-over.md) of $\mathcal{V}$, already in the $\{\vee, \cdot, 1\}$-reduct (Theorem 4.5).
3. In particular, if $\mathrm{Acc}(\mathtt{M})$ is not [decidable by a multi-stack machine](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md), then $\mathcal{V}$ (and its $\{\vee, \cdot, 1\}$-reduct) has an undecidable word problem and hence an undecidable quasiequational theory; since $\mathbf{W}_{\mathtt{M}}^+ \in \mathsf{CRL}$ for every ACM $\mathtt{M}$, every variety $\mathcal{V}$ with $\mathsf{CRL} \subseteq \mathcal{V} \subseteq \mathsf{RL}$ has an undecidable word problem (Corollary 4.6).

## Depends on

- [Residuated frame and acceptance quasiequations of an and-branching counter machine](machine-residuated-frame.md)
- [Simple and spineless equations over commutative residuated lattices](../simple-and-spineless-equations-over.md)
- [Varieties of algebras](../../../../../Algebra/algebraic-identities/undecidable-properties-of-finite-algebras/varieties-of-algebras.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Decomposition of and-branching counter machine acceptance](acm-acceptance-decomposition.md)
- [Galois algebras of commutative residuated frames and simple-equation satisfaction](galois-algebra-and-simple-equations.md)
- [Existence of an and-branching two-counter machine with undecidable acceptance](undecidable-two-counter-acm.md)
- [Decidability transfers along mapping reductions](../../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- Nikolaos Galatos and Gavin St. John, "Most simple extensions of $\mathsf{FL_e}$ are undecidable", *The Journal of Symbolic Logic* 87(3):1156–1200, 2022, doi:10.1017/jsl.2021.46 (not read; unverified); read as arXiv:2005.00645v1, <https://arxiv.org/abs/2005.00645v1>: Section 4, Lemmas 4.1–4.4, Theorem 4.5, and Corollary 4.6 of arXiv:2005.00645v1.

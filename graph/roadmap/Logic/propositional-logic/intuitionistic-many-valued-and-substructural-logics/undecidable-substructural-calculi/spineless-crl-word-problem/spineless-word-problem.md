# Commutative residuated lattices with spineless equations have undecidable word problem

**Theorem (Galatos and St. John).** Let $\Gamma$ be a finite set of [spineless simple equations](../simple-and-spineless-equations-over.md).

1. There exists an [and-branching $3$-counter machine](and-branching-counter-machines.md) $\mathtt{M}$ whose acceptance set $\mathrm{Acc}(\mathtt{M})$ is undecidable and whose [Galois algebra](machine-residuated-frame.md) $\mathbf{W}_{\mathtt{M}}^+$ belongs to $\mathsf{CRL} + \Gamma$.
2. Every [variety](../../../../../Algebra/algebraic-identities/undecidable-properties-of-finite-algebras/varieties-of-algebras.md) $\mathcal{V}$ of [residuated lattices](../simple-and-spineless-equations-over.md) with $\mathsf{CRL} + \Gamma \subseteq \mathcal{V} \subseteq \mathsf{RL}$ has an undecidable word problem (already when restricted to its $\{\vee, \cdot, 1\}$-reduct), meaning that for some finite presentation $\langle X, E \rangle$ the set of pairs of terms $(s, t)$ over $X$ such that $\mathcal{V} \models (\mathop{\&} E \implies s = t)$ is not [decidable by a multi-stack machine](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md); hence the quasiequational theory of $\mathcal{V}$ is undecidable (Theorem 5.5 and Corollary 8.14).
3. In particular, for every one-variable [basic equation](../simple-and-spineless-equations-over.md) $[n, P] : x^n \leq \bigvee_{p \in P} x^p$ ($n \geq 1$, $P \subseteq \mathbb{N}$ finite) such that $P$ contains at least two distinct positive integers, every variety $\mathcal{V}$ with $\mathsf{CRL} + [n, P] \subseteq \mathcal{V} \subseteq \mathsf{RL}$ (in particular $\mathsf{CRL} + [n, P]$) has an undecidable word problem (Theorem 7.17 and Theorem 5.5).

## Remarks

The source's claims beyond the statement above. Galatos and St. John state that for every spineless simple equation $\varepsilon$ over $\mathsf{RL}$ and every variety $\mathcal{V}$ of residuated lattices containing $\mathsf{CRL}_\varepsilon$, the word problem and quasiequational theory of the $\{\vee, \cdot, 1\}$-fragment of $\mathcal{V}$ are undecidable (Corollary 9.1, pp. 42–43 of arXiv:2005.00645v1), and that for every logic $\mathbf{L}$ between $\mathsf{FL_e} + (\varepsilon)$ and $\mathsf{FL}$, deducibility in the $\{\vee, \cdot, 1\}$-fragment of $\mathbf{L}$ is undecidable (Corollary 9.2, p. 43 of arXiv:2005.00645v1).

## Depends on

- [And-branching counter machines](and-branching-counter-machines.md)
- [Residuated frame and acceptance quasiequations of an and-branching counter machine](machine-residuated-frame.md)
- [Simple and spineless equations over commutative residuated lattices](../simple-and-spineless-equations-over.md)
- [Varieties of algebras](../../../../../Algebra/algebraic-identities/undecidable-properties-of-finite-algebras/varieties-of-algebras.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Machine-algebra satisfaction from admissibility and state-admissibility of non-mingly equations](admissibility-and-state-admissibility.md)
- [Register-admissibility in exponential counter machines under the two-variable power condition](register-admissibility-in-exponential-machines.md)
- [Spineless simple equations are characterized by the two-variable power condition for large K](spineless-iff-star-star-for-large-k.md)
- [Spineless one-variable basic equations](one-variable-spineless-equations.md)

## Sources

- Nikolaos Galatos and Gavin St. John, "Most simple extensions of $\mathsf{FL_e}$ are undecidable", *The Journal of Symbolic Logic* 87(3):1156–1200, 2022, doi:10.1017/jsl.2021.46 (not read; unverified); read as arXiv:2005.00645v1, <https://arxiv.org/abs/2005.00645v1>: Theorem 5.5, Theorem 7.17, Corollary 8.14, and Section 9 (Corollaries 9.1 and 9.2) of arXiv:2005.00645v1.
